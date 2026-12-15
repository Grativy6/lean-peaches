"""Offline checks of interval labels, separately from the Lean proofs."""
import itertools
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from codec import Codebook, layers, witness
from turns import merge, packet, question, reopen


def intervals(n):
    return [(a, b) for a in range(1,n+1) for b in range(a,n+1)]


def nonempty_sets(items):
    for i in range(1, len(items)+1):
        yield from itertools.combinations(items, i)


class TestIntervalLabels(unittest.TestCase):
    def test_every_log_through_five_links(self):
        for n, count, bits in [(1,1,0), (2,6,3), (3,30,5), (4,156,8), (5,867,10)]:
            book = Codebook(n)
            self.assertEqual((book.count,book.bits), (count,bits))
            observed=set()
            for rows in nonempty_sets(intervals(n)):
                expected=sorted((a,b) for a,b in rows
                    if sum(a<=l<=r<=b for l,r in rows)<=2)
                data=book.pack(rows)
                observed.add(data)
                self.assertEqual(book.unpack(data),expected)
            self.assertEqual(len(observed),count)
            for i in range(count):
                self.assertEqual(book.rank(book.unrank(i)), i)

    def test_every_four_link_query_and_the_converse(self):
        # A direct truth table, without the reduction to minimal intervals.
        book=Codebook(4)
        candidates=intervals(4)
        masks={v:sum(1<<(j-1) for j in range(v[0],v[1]+1)) for v in candidates}
        def profile(rows):
            return tuple(any(x!=ignored and not (masks[x]&lost) for x in rows)
                         for lost in range(16) for ignored in [None,*candidates])
        label_for={}
        for rows in nonempty_sets(candidates):
            data=book.pack(rows)
            answers=profile(rows)
            self.assertEqual(profile(book.unpack(data)),answers)
            self.assertEqual(label_for.setdefault(answers,data),data)
        self.assertEqual(len(label_for),156)

    def test_a_second_withdrawal_can_expose_an_omission(self):
        book=Codebook(4)
        a=[(1,1),(1,2)]
        b=[*a,(1,3)]
        item=packet(book,a)
        self.assertEqual(item,packet(book,b[::-1]))
        self.assertEqual(question(book,item,[],[(1,1)])["entries"][0]["result"],
                         {"survives":True,"witness":(1,2)})
        self.assertFalse(question(book,item,[2],[(1,1)])["entries"][0]["result"]["survives"])
        missing=set(a)
        self.assertFalse(set(a)-missing)
        self.assertTrue(set(b)-missing)
        with self.assertRaisesRegex(ValueError,"Two named"):
            question(book,item,[],a)
        self.assertEqual(book.unpack(book.pack(a)),a)

    def test_scope_checked_union_is_exact(self):
        book = Codebook(4)
        records = [[(1,1),(1,2),(1,3)], [(1,3),(3,4)], [(1,4),(3,3)]]
        a, b, c = [packet(book, row, "same") for row in records]
        direct = packet(book, set().union(*records), "same")
        self.assertEqual(merge(book, [a,b,c]), direct)
        self.assertEqual(merge(book, [a,merge(book,[b,c])]), direct)
        self.assertEqual(merge(book, [b,c,a]), direct)
        self.assertEqual(merge(book, [a,a]), a)
        for other in [None, "other"]:
            with self.assertRaisesRegex(ValueError, "scopes differ"):
                merge(book, [a,packet(book, records[0], other)])
        with self.assertRaises(ValueError):
            merge(book, [a,dict(b, scope="other")])
        # Exhaust the pairwise merge operation on all smaller three-link logs.
        small = Codebook(3)
        logs = list(nonempty_sets(intervals(3)))
        packed = [packet(small, rows) for rows in logs]
        for i, x in enumerate(logs):
            for j, y in enumerate(logs):
                self.assertEqual(merge(small, [packed[i], packed[j]]), packet(small, set(x+y)))

    def test_context_and_corruption(self):
        book=Codebook(4)
        item=packet(book,[(1,1)])
        self.assertNotEqual(item,packet(book,[(1,2)]))
        for invalid in [dict(item,links=5),dict(item,label="00"),
                        dict(item,profile="other"),dict(item,note="changed")]:
            with self.assertRaises(ValueError):
                reopen(book,invalid)
        with self.assertRaises(ValueError):
            reopen(book,item,"sha256:"+"0"*64)
        for invalid in [b"", b"\x00\x00", b"\xff"]:
            with self.assertRaises(ValueError):
                book.unpack(invalid)
        for invalid in [[],[(2,1)],[(0,1)],[(2,5)],[(True,2)],[(1,2),(1,2)]]:
            with self.assertRaises(ValueError):
                book.pack(invalid)
        with self.assertRaises(ValueError):
            witness(4,[(1,1)],lost=[0])
        zero=Codebook(1)
        self.assertEqual(zero.unpack(b""),[(1,1)])

    def test_large_book(self):
        book=Codebook(137)
        self.assertEqual((book.bits,book.width),(400,50))
        rng=random.Random(137)
        for raw in [0,book.count-1,*(rng.randrange(book.count) for _ in range(64))]:
            restored=book.unrank(raw)
            self.assertEqual(book.rank(restored),raw)
        full=intervals(137)
        reduced=book.unpack(book.pack(full))
        self.assertEqual(reduced,[(i,i) for i in range(1,138)])
        self.assertEqual(layers(137,full)[1],[])

    def test_cli_respects_the_declared_line(self):
        cmd=[sys.executable, "-B", "-S", str(HERE/"turns.py")]
        data=subprocess.check_output(cmd+["pack","4",str(HERE/"returns.json")])
        self.assertEqual(json.loads(data)["label"],"37")
        reply=subprocess.check_output(cmd+["ask","4","-","--ignore","1","1","--chapter"],input=data)
        entry=json.loads(reply)["entries"][0]
        self.assertEqual(entry["result"],{"survives":True,"witness":[1,2]})
        changed = subprocess.check_output(cmd+["ask","4","-","--ignore","1","1","--ignore","1","1",
                                               "--without","2","--without","4","--chapter"],input=data)
        revised=json.loads(changed)["entries"][0]
        self.assertEqual(revised["input"]["unavailable"], [2,4])
        self.assertFalse(revised["result"]["survives"])
        for args,bad in [(["ask","5","-"],data),
                         (["ask","4","-","--ignore","1","1","--ignore","1","2"],data),
                         (["ask","4","-"],b'{"links":4,"links":5}'),
                         (["pack","4","-"],b'[[1,2],[1,2]]')]:
            result=subprocess.run(cmd+args,input=bad,capture_output=True)
            self.assertNotEqual(result.returncode,0)
            self.assertFalse(result.stdout)


if __name__=="__main__":
    unittest.main()
