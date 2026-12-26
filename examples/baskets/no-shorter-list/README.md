# No shorter list

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Walk the proof](index.html) · [Triangle table](triangle.tsv) · [Proof map](MAP.md) · [Local receipt tool](certify.py)

## Human notes

Someone hands a buyer three disputed lines. Together those lines rule out every supplied quote. Removing any one line lets a quote back in. **Could a different, shorter list settle the same dispute?**

Sometimes yes. The **Can’t trim** example has two indispensable lines in one review, with a one-line answer elsewhere. The previous proof of irreducibility is valid on that longer list. Both systems reject a claim that it is shortest.

The new checker asks for both bounds. It checks a concrete conflict **and that every shorter selection has a supporting quote**. The receipt is relative to a fixed table of exact disagreements. The buyer still has to confirm the item mapping, currency, units, terms, relevant quotes and any permission to combine them.

## Try the triangle

| Item | Invoice | Quote A | Quote B | Quote C |
| --- | ---: | ---: | ---: | ---: |
| Cut plate | 450 | **460** | **475** | 450 |
| Weld frame | 320 | **300** | 320 | **310** |
| Finish | 140 | 140 | **160** | **155** |

Pick **Show a minimum**. Plate and welding together eliminate every quote. Pick **Try fewer**. With one line to spend, start with A.

- Any successful challenge must address plate or welding, because A matches finish.
- Pick plate. C matches the invoice there and the one slot is gone.
- Undo. Pick welding. B survives that version.

No one-line challenge works. Each pair of quotes shares a mismatch, so there is no pair of quotes with disjoint mismatch sets to establish the lower bound. Checking the branches succeeds anyway. The search finds three tied two-line choices. The included receipt formally certifies one of them.

Select **One per quote** for the earlier four-line example. Two challenges leave one quote standing. Three lines are enough.

## How the proof works

Start with a pool of live quotes, initially every quote. The question at each step is whether **every** selection of at most k more lines has at least one match in this pool. A different quote may support each selection.

1. With zero slots left, the answer is yes exactly when the pool is nonempty.
2. With a slot left, choose any live quote. Any selection defeating all quotes has to include some line that this quote misses.
3. For each such line, spend one slot and keep precisely the quotes agreeing with that line. Check the smaller question for this new pool.

Both directions hold. In one direction, add the chosen line to a shorter view and obtain a match for both. In the other, take a proposed selection. If it already agrees with the chosen quote, it has a witness. Otherwise take out one mismatched line, use the corresponding branch on the remaining selection, and restore the removed line. The branch admitted only quotes matching that line.

The order in which the proof chooses a live quote may change its size. It cannot change the truth of this test. An empty pool cannot be used as the base of a successful lower-bound proof.

Now let s be the size of the proposed conflict. For positive s, verify that the selected lines eliminate every quote and the full starting pool survives a budget of s−1. This certifies the minimum among all views, including ones that use other lines. The empty conflict is minimal exactly when there are no quotes. If there is a whole match the program proves that instead.

## Use a table on your machine

Start with [the sample](triangle.tsv). A UTF-8 tab-separated table uses headers **Line** and **Invoice**, followed by one header per quote. Align exact nonnegative amounts with up to nine digits before the decimal point and two after it. Supply 1–17 items and 1–64 quotes. One pasted table must use consistent terms. An empty cell is a missing observation and stops this review.

The browser previews the argument offline. With the [tools installed](MAP.md), check the supplied example or create a local receipt from a separate file.

~~~sh
python3 -B certify.py --table triangle.tsv --compare examples/demo
python3 -B certify.py --table example.tsv --save my-review
python3 -B certify.py --table example.tsv --compare my-review
~~~

A saved record includes the disagreement pattern and a digest of the original bytes. A grid-only review is also available. Use an independent source when comparing something received. The proof does not establish who supplied a file or when. Even a pattern of disagreements may disclose sensitive information.

## What changed under challenge

The same longer example passed a check of each removal and failed a check of the minimum. Omitting a required branch also failed. So did reusing a quote after a selected line eliminated it. Inspect the [negative controls](results/Agreement.txt).

The browser and two executable searches report all ties. The formal claim concerns the price of the displayed witness in the supplied grid. It leaves the total number of ties and the connection between prices and bits to separate checks.

## Unresolved

If several shortest conflicts exist, which lines must appear in every one of them? What if someone refuses to release a particular line?
