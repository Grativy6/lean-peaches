"""Replay the signed question fixtures using three trusted local checkouts."""
import argparse
import hashlib
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
CHAPTER = ROOT / "examples" / "handoff"


def require(test, message):
    if not test:
        raise ValueError(message)


def replay(clean, book):
    sys.path[:0] = [str(book), str(clean/"pilots"/"disclosure"), str(CHAPTER)]
    from peaches_book.floor import strict_json_loads
    from compare_stamps import compare, signed_terms
    import check_questions as math
    from which_question import inspect_packet

    here = book / "vectors" / "which-question"
    data = (here / "packet.json").read_bytes()
    packet = strict_json_loads(data)
    digest = hashlib.sha256(data).hexdigest()
    stamps = [(here / (name + ".floor.json")).read_bytes() for name in ("porch", "dust")]
    report = compare(digest, *stamps)
    require(report["scope_of_comparison"] == "one_key_on_this_subject", "Issuer or subject mismatch")
    require(packet["axes"] == ["A","B","C","D"] and packet["balances"] == [1,0,0,0],
            "Wrong labels or report")
    require(packet["slots"] == ["AB","AC","AD","BC","BD","CD","P","Q"],"Wrong order")
    require(packet["pair_count"] == 8, "Wrong pair count")
    gram = packet["pair_sums_gram"]
    require(gram == [[17,0,0,0],[0,7,0,0],[0,0,45,0],[0,0,0,0]],"Wrong geometry")
    expected = packet["squares"]
    for bit, raw in enumerate(stamps):
        terms = signed_terms(raw)["terms"]
        require(terms["permissions"] == {}, "Unexpected permission statement")
        item = terms["decisions"]
        require(item["slot"] == "Q" and item["quantity"] == "squared_distance","Wrong quantity")
        a, b = (strict_json_loads(item[name+"_allocation"]) for name in ("first","second"))
        require(len(a)==len(b)==4 and sum(a)==sum(b)==8 and
                all(type(v) is int and v>=0 for v in a+b), "Invalid allocation")
        w = tuple(x-y for x,y in zip(a,b))
        require(w == ((1,2,-4,1),(1,7,-3,-5))[bit], "Wrong question")
        require(sum(w[i]*gram[i][j]*w[j] for i in range(4) for j in range(4))==765,
                "The signed comparison no longer yields 765")
        require(math.packet(math.TIE,bit) == expected, "Geometry and stamp disagree")
        print("Verified signed difference", w, "with square", expected[-1])
    require(compare("0"*64,*stamps)["same_subject_here"] is False,"Wrong digest accepted")
    for example,tag,states in (
            (math.RECEIVED,"000",[0,3,3,3]),
            (math.packet(math.PORCH,1),"011",[1,1,3,3]),
            (expected,"010",[2,2,2,3])):
        for n,count in enumerate(states):
            answers = inspect_packet(example,tag[:n])
            status = [answers[k] is not None for k in ("geometry","original_squares","question")]
            require(status == [i<count for i in range(3)], "Unexpected surviving information")
    require(inspect_packet(math.RECEIVED)["conclusion"]=="open", "Dissent lost")
    require(inspect_packet(math.RECEIVED,cutoff=24)["conclusion"]=="yes", "Agreement lost")
    print("One synthetic issuer. Two signed comparisons. All twelve handoffs agree.")


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--clean",required=True,type=Path)
    cli.add_argument("--book",required=True,type=Path)
    args=cli.parse_args()
    replay(args.clean.resolve(),args.book.resolve())
