use offer::{Mark, join, with_offer};
fn main() {
    let same = Mark { terms: 17, slot: 0 };
    with_offer(same, |first| {
        let old = first.buyer_yes();
        with_offer(same, |next| {
            let _mixed = join(old, next.seller_yes());
        });
    });
}
