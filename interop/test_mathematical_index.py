import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from compare_stamps import lookup_declaration


class MathematicalIndexTest(unittest.TestCase):
    def test_exact_numbers_are_compared_in_the_lookup_not_in_the_signature_envelope(self):
        with TemporaryDirectory() as directory:
            index = Path(directory) / "measurement.json"
            numerator = "91234567890123456789012345678901234567890123456789012345678901234567890"
            item = ('{"key":"measure","declaration":"Sample.measure","large":' + numerator
                    + ',"reading":1.00000000000000000001,"condition":null}')
            index.write_bytes(('{"chapter":"Measured","revision":1,"entries":[' + item + ']}').encode())
            ix = hashlib.sha256(index.read_bytes()).hexdigest()
            manifest = f"{ix}  reader/keystones/{index.name}\n".encode()
            digest = hashlib.sha256(manifest).hexdigest()
            record = ('{"profile":"clean-peaches.lookup/1","index":"measurement.json",'
                      '"index_sha256":"sha256:' + ix + '","checkpoint":{"sha256":"sha256:' + digest
                      + '"},"chapter":{"chapter":"Measured","revision":1},"entry":' + item + '}')

            def read(text):
                return lookup_declaration(manifest, digest, text.encode(), index)

            self.assertEqual(read(record), "Sample.measure")
            for edited in [
                record.replace(numerator, str(int(numerator) + 1)),
                record.replace("1.00000000000000000001", "1.00000000000000000002"),
                record.replace('"revision":1', '"revision":true'),
                record.replace('"condition":null', '"condition":false'),
                record.replace(',"condition":null', ""),
            ]:
                with self.assertRaisesRegex(ValueError, "differs"):
                    read(edited)
            with self.assertRaisesRegex(ValueError, "Repeated"):
                read(record.replace('"condition":null', '"condition":null,"condition":null'))
