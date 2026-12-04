use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::{One, Pow, Zero};
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub const ROW: &str = "row.bundles";
pub const SLICE: &str = "fibre.address";
pub const SCALE: &str = "box.scale-reading";
pub const IDEAL: &str = "ideal.allowance";
pub const SLOPE: &str = "row.slope";

pub(super) fn integer(text: &str, name: &str) -> Result<BigInt, String> {
    text.parse()
        .map_err(|_| format!("Give {name} as a signed integer."))
}

fn positive_integer(text: &str, name: &str) -> Result<BigUint, String> {
    let n: BigUint = text
        .parse()
        .map_err(|_| format!("Give {name} as a positive integer."))?;
    if n.is_zero() {
        return Err(format!("{name} must be positive."));
    }
    Ok(n)
}

pub(super) fn rational(text: &str, name: &str) -> Result<BigRational, String> {
    text.parse()
        .map_err(|_| format!("Give {name} as an integer or a fraction with nonzero denominator."))
}

fn row(args: &[String]) -> Result<Value, String> {
    let pairs = args.chunks_exact(2);
    if !pairs.remainder().is_empty() {
        return Err(
            "Each signed coefficient needs its coordinate. Example: --work row.bundles 3 10 -1 21"
                .into(),
        );
    }
    let mut reading = BigInt::ZERO;
    let mut coordinates = Vec::new();
    let mut expression = String::new();
    for pair in pairs {
        let coefficient = integer(&pair[0], "the coefficient")?;
        let coordinate = integer(&pair[1], "the coordinate")?;
        reading += &coefficient * &coordinate;
        if !expression.is_empty() {
            expression.push_str(if coefficient < BigInt::ZERO {
                " − "
            } else {
                " + "
            });
        } else if coefficient < BigInt::ZERO {
            expression.push('−');
        }
        if !coefficient.magnitude().is_one() {
            expression.push_str(&format!("{} × ", coefficient.magnitude()));
        }
        if coordinate < BigInt::ZERO {
            expression.push_str(&format!("({coordinate})"));
        } else {
            expression.push_str(&coordinate.to_string());
        }
        coordinates.push(coordinate);
    }
    if expression.is_empty() {
        expression.push('0');
    }
    let first_failure = coordinates.iter().position(|x| {
        if reading.is_zero() {
            !x.is_zero()
        } else {
            !(x % &reading).is_zero()
        }
    });
    let returns = first_failure.is_none();
    let probe = if !reading.is_zero() {
        Some(BigRational::new(BigInt::one(), reading.clone()))
    } else {
        first_failure.map(|i| BigRational::new(BigInt::one(), &coordinates[i] * 2))
    };
    let mut sample = Value::Null;
    let explanation = match probe {
        Some(u) => {
            let scaled_row = &u * &reading;
            let scaled: Vec<_> = coordinates.iter().map(|x| (&u * x).to_string()).collect();
            let reason = match first_failure {
                Some(i) => format!("Coordinate {} becomes {}. The return fails at this scale.", i+1,scaled[i]),
                None => "These whole coordinates are the return coefficients. They work at every passing scale.".to_owned(),
            };
            let text = format!(
                "At u = {u}, the row gives {scaled_row} and the coordinates give [{}]. {reason}",
                scaled.join(", ")
            );
            sample = json!({"u":u.to_string(),"row_value":scaled_row.to_string(),"coordinate_values":scaled});
            text
        }
        None if coordinates.is_empty() => {
            "The empty row reads zero. Every rational scale passes its empty coordinate test."
                .to_owned()
        }
        None => "The row and every coordinate are zero. Every rational scale passes both tests."
            .to_owned(),
    };
    let mut explanation = format!("{expression} = {reading}. {explanation}");
    if reading > BigInt::zero() && coordinates.iter().all(|x| *x >= BigInt::zero()) {
        use num_integer::Integer;
        let grouped: Vec<_> = coordinates
            .iter()
            .map(|x| {
                let (q, r) = x.div_rem(&reading);
                format!("{x} = {q} × {reading} + {r}")
            })
            .collect();
        explanation.push_str(&format!(" Bundles of {reading}: {}.", grouped.join(", ")));
    }
    Ok(
        json!({"question":ROW,"input":args,"reading":reading.to_string(),"expression":expression,"return_holds":returns,
        "first_failing_coordinate":first_failure.map(|i| i+1),"probe":sample,"answer":explanation,
        "declarations":["CleanPeaches.IntegerRow.forward","CleanPeaches.IntegerRow.returns_iff",
            "CleanPeaches.IntegerRow.separating_probe"]}),
    )
}

fn slice(args: &[String]) -> Result<Value, String> {
    let [side, raw_address, raw_shift, supplied @ ..] = args else {
        return Err("Give old or new, an address, a shift, and any known OLD=MASS samples.".into());
    };
    let address = integer(raw_address, "the address")?;
    let shift = integer(raw_shift, "the shift")?;
    let (old, new) = match side.as_str() {
        "old" => (address.clone(), &address + &shift),
        "new" => (&address - &shift, address),
        _ => return Err("The supplied address belongs to either the old or the new board.".into()),
    };
    let mut table = BTreeMap::new();
    for item in supplied {
        let (slot, amount) = item
            .split_once('=')
            .ok_or("Write each old sample as OLD=MASS.")?;
        let k = integer(slot, "an old sample address")?;
        let mass = rational(amount, "a sample mass")?;
        if mass < BigRational::zero() {
            return Err("A mass must be nonnegative.".into());
        }
        if let Some(previous) = table.insert(k.clone(), mass.clone()) {
            if previous != mass {
                return Err(format!(
                    "Two different masses were supplied for old address {k}."
                ));
            }
        }
    }
    let mass = table.get(&old).map(ToString::to_string);
    let detail = match &mass {
        Some(n) => format!("The tag still weighs {n}."),
        None => format!("The mass is unresolved. Read old address {old} to supply it."),
    };
    Ok(
        json!({"question":SLICE,"input":args,"old_address":old.to_string(),"new_address":new.to_string(),
        "shift":shift.to_string(),"mass":mass,"answer":format!("Old slot {old} → new slot {new}. {detail}"),
        "declarations":["CleanPeaches.Address.old_at_new","CleanPeaches.Address.missing_old_slot"]}),
    )
}

fn scale(args: &[String]) -> Result<Value, String> {
    let (n, d, value, upper) = match args {
        [n, d, value] => (n, d, value, false),
        [n, d, relation, value] if relation == "at-most" => (n, d, value, true),
        _ => return Err("Give DIMENSION FACTOR [at-most] UNIT_AMOUNT.".into()),
    };
    let n = positive_integer(n, "dimension")?;
    let d = rational(d, "the pushforward factor")?;
    let base = rational(value, "the unit-box amount")?;
    if d <= BigRational::zero() || base < BigRational::zero() {
        return Err(
            "The scale factor must be positive and the starting integral must be nonnegative."
                .into(),
        );
    }
    let exponent = &n - 1u8;
    let factor = Pow::pow(&d, &exponent);
    let total = &base * &factor;
    let relation = if upper { "at most" } else { "exactly" };
    let mut result = json!({"question":SCALE,"input":args,"exponent":exponent.to_string(),"factor":factor.to_string(),
        "relation":relation,"answer":format!("The {n} coordinates contribute one scale factor each. The content already carries one, leaving {d}^{exponent} = {factor}. The scaled integral is {relation} {factor} × {base} = {total}."),
        "declarations":["CleanPeaches.Quadric.ChartData.content_box_scale"]});
    result[if upper { "upper_bound" } else { "integral" }] = total.to_string().into();
    Ok(result)
}

fn allowance(args: &[String]) -> Result<Value, String> {
    let [index, k] = args else {
        return Err(
            "Give the positive ideal index and the positive number of selected coordinates.".into(),
        );
    };
    let n = positive_integer(index, "index")?;
    let k = positive_integer(k, "number of coordinates")?;
    let volume = BigRational::new(BigInt::one(), BigInt::from(Pow::pow(&n, &k)));
    let budget = &volume * BigInt::from(n.clone());
    Ok(
        json!({"question":IDEAL,"input":args,"box_volume":volume.to_string(),"weight":n.to_string(),"allowance":budget.to_string(),
        "answer":format!("The selected box has volume {volume} and content {n}. That gives allowance {budget}. Covering boxes may overlap, so summing their allowances gives an upper bound."),
        "declarations":["CleanPeaches.Quadric.ChartData.idealBox_volume","CleanPeaches.Quadric.ChartData.unitBox_content_le"]}),
    )
}

fn slope(args: &[String]) -> Result<Value, String> {
    let [old, shift, new] = args else {
        return Err(
            "Give the old reading, the signed change in one coordinate, and the new reading."
                .into(),
        );
    };
    let before = integer(old, "the old reading")?;
    let displacement = integer(shift, "the coordinate change")?;
    let after = integer(new, "the new reading")?;
    let difference = after - before;
    let (kind, coefficient, reason) = if displacement.is_zero() {
        if difference.is_zero() {
            ("any", None, "The coordinate and the reading both stayed put. Every integer coefficient fits these observations.".to_owned())
        } else {
            ("none", None, format!("The coordinate stayed put. Its contribution could only change by zero, yet the reading changed by {difference}."))
        }
    } else {
        let candidate = BigRational::new(difference.clone(), displacement.clone());
        if candidate.is_integer() {
            ("one", Some(candidate.to_integer().to_string()), format!("The reading moved by {difference} for a coordinate move of {displacement}. Dividing gives the signed coefficient {candidate}."))
        } else {
            ("none", None, format!("The reading moved by {difference} for a coordinate move of {displacement}. Their ratio is {candidate}. An integer coefficient cannot give that change."))
        }
    };
    Ok(
        json!({"question": SLOPE, "input": args, "reading_change": difference.to_string(),
        "coordinate_change": displacement.to_string(), "compatible_coefficients": kind,
        "coefficient": coefficient, "answer": reason,
        "declarations":["CleanPeaches.SignedEdit.coordinate","CleanPeaches.SignedEdit.compatible",
            "CleanPeaches.SignedEdit.identify","CleanPeaches.SignedEdit.decodes_change"]}),
    )
}

pub fn evaluate(key: &str, args: &[String]) -> Result<Value, String> {
    match key {
        ROW => row(args),
        SLICE => slice(args),
        SCALE => scale(args),
        IDEAL => allowance(args),
        SLOPE => slope(args),
        _ => Err(format!(
            "Unknown worked question '{key}'. Available: {ROW}, {SLICE}, {SCALE}, {IDEAL}, {SLOPE}."
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(key: &str, args: &str) -> Result<Value, String> {
        evaluate(
            key,
            &args
                .split_whitespace()
                .map(str::to_owned)
                .collect::<Vec<_>>(),
        )
    }

    #[test]
    fn row_covers_fractional_negative_and_cancelled_readings() {
        let r = run(ROW, "3 10 -1 21").unwrap();
        assert_eq!(r["reading"], "9");
        assert_eq!(r["probe"]["coordinate_values"], json!(["10/9", "7/3"]));
        assert_eq!(r["return_holds"], false);
        let r = run(ROW, "1 -6 1 3").unwrap();
        assert_eq!(r["return_holds"], true);
        assert_eq!(r["probe"]["u"], "-1/3");
        let r = run(ROW, "2 -3 -1 -6").unwrap();
        assert_eq!(r["probe"]["u"], "-1/6");
        assert_eq!(r["probe"]["row_value"], "0");
        assert_eq!(r["probe"]["coordinate_values"][0], "1/2");
        let e = run(ROW, "").unwrap();
        let z = run(ROW, "9 0").unwrap();
        assert_eq!(e["return_holds"], true);
        assert_eq!(e["probe"], Value::Null);
        assert_ne!(e["input"], z["input"]);
        assert!(run(ROW, "3 4 5").is_err());
    }

    #[test]
    fn shifted_slots_separate_unknown_from_zero() {
        let f = run(SLICE, "old -5 -3 -5=0").unwrap();
        assert_eq!(f["new_address"], "-8");
        assert_eq!(f["mass"], "0");
        let b = run(SLICE, "new -8 -3 -5=2/4").unwrap();
        assert_eq!(b["old_address"], "-5");
        assert_eq!(b["mass"], "1/2");
        let u = run(SLICE, "new -8 -3 -8=0").unwrap();
        assert_eq!(u["mass"], Value::Null);
        assert!(run(SLICE, "new 2 1 1=2 1=3").is_err());
        assert!(run(SLICE, "new 2 1 1=-1").is_err());
    }

    #[test]
    fn scale_and_ideal_keep_their_direction_and_domain() {
        assert_eq!(run(SCALE, "5 3 7/2").unwrap()["integral"], "567/2");
        assert_eq!(run(SCALE, "1 2/3 7/2").unwrap()["factor"], "1");
        let bounded = run(SCALE, "4 2 at-most 4").unwrap();
        assert_eq!(bounded["upper_bound"], "32");
        assert!(bounded.get("integral").is_none());
        assert_eq!(run(SCALE, "2 1/2 0").unwrap()["integral"], "0");
        assert_eq!(run(IDEAL, "5 4").unwrap()["allowance"], "1/125");
        assert_eq!(run(IDEAL, "9 1").unwrap()["allowance"], "1");
        for args in ["0 1 3", "2 0 1", "2 1 -3", "2 1/0 1"] {
            assert!(run(SCALE, args).is_err());
        }
        assert!(run(IDEAL, "0 2").is_err());
        assert!(run(IDEAL, "2 0").is_err());
    }
}
