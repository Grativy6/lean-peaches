"""A short replay of the final cut, using the supplied three quotient tables."""
from replay import root
import last

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    result = last.check(root / 'quotients.txt', root / 'last-candidates.txt')
    assert result == {
        ('midpoint', 10440): 12, ('midpoint', 10449): 1,
        ('C', 10611, 5, (2, 2, 2, 2, 2)): 1,
    }
