//! Apply a signed change to y after interpreting a received x-even state.
//! The table supplies the starting value. The update follows R = 3x - y at fixed x.

use super::Resolution;
use num_bigint::{BigInt, Sign};
use serde::Serialize;

#[derive(Serialize)]
struct Worked<'a> {
    source_reading: &'a str,
    old_r: String,
    new_r: String,
    x_even_answer: &'a str,
}

pub(super) fn render(
    old: &Resolution<'_>,
    operation: &str,
    amount: &str,
    json: bool,
) -> Result<String, String> {
    if old.question != "x-even" {
        return Err(format!(
            "This worked row edit uses the question x-even. The receipt asks {:?}.",
            old.question
        ));
    }
    let amount: BigInt = amount
        .parse()
        .map_err(|_| "Give the change as a signed decimal integer.")?;
    let (delta_y, verb) = match operation {
        "add-to-y" => (amount.clone(), "add"),
        "subtract-from-y" => (-&amount, "subtract"),
        _ => return Err("Choose add-to-y or subtract-from-y.".into()),
    };
    let delta_r = -&delta_y;
    let mut paths = Vec::new();
    for option in &old.possibilities {
        let r: BigInt = option.reading.parse().map_err(|_| {
            format!(
                "Reading {:?} is not a decimal integer for R = 3x - y.",
                option.reading
            )
        })?;
        paths.push(Worked {
            source_reading: option.reading,
            old_r: r.to_string(),
            new_r: (r + &delta_r).to_string(),
            x_even_answer: option.answer,
        });
    }
    let first = &paths.first().ok_or("No feasible starting reading.")?.new_r;
    let new_reading = paths.iter().all(|p| p.new_r == *first).then_some(first);
    if json {
        let mut result = serde_json::json!({
            "rule": "R = 3x - y", "x": "fixed", "operation": operation, "amount": amount.to_string(),
            "delta_y": delta_y.to_string(), "delta_r": delta_r.to_string(),
            "source_state": old, "possibilities_after_edit": paths,
            "new_reading_status": if new_reading.is_some() { "resolved" } else { "unresolved" },
            "x_even_status": old.answer_status,
        });
        if let Some(value) = new_reading {
            result["new_reading"] = serde_json::json!(value);
        }
        if let Some(value) = old.answer {
            result["x_even_answer"] = serde_json::json!(value);
        }
        return serde_json::to_string_pretty(&result).map_err(|e| e.to_string());
    }

    let change = if verb == "add" {
        format!("add {amount} to y")
    } else {
        format!("subtract {amount} from y")
    };
    let sign = if delta_r.sign() == Sign::Minus {
        "−"
    } else {
        "+"
    };
    let mut lines = vec![
        "1. Match the label on the slip to its starting reading.".into(),
        old.text(),
        format!("2. Keep x fixed, {change}, then recalculate R = 3x − y."),
    ];
    for path in &paths {
        lines.push(format!(
            "{} {sign} {} = {}. The x-even answer stays {:?}.",
            path.old_r,
            delta_r.magnitude(),
            path.new_r,
            path.x_even_answer
        ));
    }
    Ok(lines.join("\n"))
}
