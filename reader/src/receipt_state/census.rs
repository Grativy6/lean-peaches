use super::Report;
use serde_json::json;
use std::collections::BTreeSet;

// Enumerate entire assignments independently of the receiver's column-count algorithm.
// An open roster can be completed by adding one fresh state for each missing decoder cell.
#[test]
fn reported_pairs_match_all_completions() {
    let mut queries = 0;
    for widths in [[1usize, 1usize], [2, 1], [2, 2]] {
        let words = [["same", "east"], ["same", "west"]];
        let decoder: Vec<_> = (0..2)
            .map(|r| {
                json!({
                    "reading":r.to_string(),"answers_in_label_order":&words[r][..widths[r]]
                })
            })
            .collect();
        let cells = (0..2).fold(0u8, |mask, r| mask | (((1 << widths[r]) - 1) << (2 * r)));
        for count in 1usize..=4 {
            for mut code in 0..6usize.pow(count as u32) {
                let mut slips = Vec::new();
                let mut pins = Vec::new();
                for i in 0..count {
                    let digit = code % 6;
                    code /= 6;
                    let (label, which) = (digit % 2, digit / 2);
                    let mut slip = json!({"state":i.to_string(),"label":label});
                    let given = which.checked_sub(1);
                    if let Some(row) = given {
                        slip["reading"] = row.to_string().into();
                    } else if i % 2 == 1 {
                        slip["reading"] = serde_json::Value::Null;
                    }
                    slips.push(slip);
                    pins.push((label, given));
                }
                for open in [false, true] {
                    let mut alternatives = vec![BTreeSet::new(); count];
                    for board in 0..(1usize << count) {
                        let mut seen = 0u8;
                        let mut placement = Vec::new();
                        for (i, &(label, given)) in pins.iter().enumerate() {
                            let row = (board >> i) & 1;
                            if label >= widths[row] || given.is_some_and(|g| g != row) {
                                break;
                            }
                            seen |= 1 << (2 * row + label);
                            placement.push((row.to_string(), words[row][label].to_owned()));
                        }
                        if placement.len() == count && (open || seen == cells) {
                            for (dest, pair) in alternatives.iter_mut().zip(placement) {
                                dest.insert(pair);
                            }
                        }
                    }
                    let width = *widths.iter().max().unwrap();
                    let report: Report =
                        serde_json::from_value(json!({"question":"side","states":count,
                        "coverage":if open {"open-roster"} else {"complete"},
                        "reachable_readings":2,"labels_needed":width,"fixed_width_bits":width-1,
                        "decoder":decoder,"receipts":slips}))
                        .unwrap();
                    for (i, expected) in alternatives.iter().enumerate() {
                        queries += 1;
                        let answer = report.resolve(&i.to_string(), "census".into());
                        if expected.is_empty() {
                            assert!(answer.is_err());
                            continue;
                        }
                        let answer = answer.unwrap();
                        let actual: BTreeSet<_> = answer
                            .possibilities
                            .iter()
                            .map(|p| (p.reading.to_owned(), p.answer.to_owned()))
                            .collect();
                        assert_eq!(&actual, expected);
                        let labels: BTreeSet<_> =
                            expected.iter().map(|(_, a)| a.as_str()).collect();
                        assert_eq!(answer.answer.is_some(), labels.len() == 1);
                        assert_eq!(answer.reading.is_some(), expected.len() == 1);
                    }
                }
            }
        }
    }
    assert_eq!(queries, 35_460);
}
