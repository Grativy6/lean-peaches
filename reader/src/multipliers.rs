use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use serde_json::{json, Value};

/// Count residues in 0..q annihilating every coordinate. The gcd also gives the stride
/// of the complete list, so the reader represents all accepted residues by their count and stride.
pub fn calculate(args: &[String]) -> Result<Value, String> {
    let (raw_modulus, entries) = args.split_first()
        .ok_or("Supply a positive modulus, followed by any signed integer coordinates.")?;
    let modulus: BigUint = raw_modulus.parse().map_err(|_| "The modulus must be a positive integer.")?;
    if modulus == BigUint::ZERO {
        return Err("The modulus must be positive.".into());
    }
    let mut count = modulus.clone();
    for (index, text) in entries.iter().enumerate() {
        let coordinate: BigInt = text.parse()
            .map_err(|_| format!("Coordinate {} must be a signed integer.", index + 1))?;
        count = count.gcd(coordinate.magnitude());
    }
    let stride = &modulus / &count;
    Ok(json!({
        "modulus": modulus.to_string(),
        "coordinates": entries,
        "count": count.to_string(),
        "stride": stride.to_string(),
        "range": "0 <= a < modulus",
        "declaration": "CleanPeaches.ResidueMultipliers.count",
        "enumeration": "CleanPeaches.ResidueMultipliers.enumerate",
        "question": "residue.multipliers"
    }))
}
