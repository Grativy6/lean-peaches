use offer::{Mark, join, with_offer};
fn main() {
    with_offer(Mark { terms: 17, slot: 0 }, |current| {
        let _mixed = join(current.buyer_yes(), current.buyer_yes());
    });
}
