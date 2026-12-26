use offer::{Mark, join, with_offer};
fn main() {
    with_offer(Mark { terms: 17, slot: 0 }, |current| {
        let old = current.buyer_yes();
        let _one = join(old, current.seller_yes());
        let _two = join(old, current.seller_yes());
    });
}
