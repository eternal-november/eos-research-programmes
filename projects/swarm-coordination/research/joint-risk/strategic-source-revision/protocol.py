"""Wire meaning in the closed civil simulation; these are not real payments."""
OLD=(7,12,1)
NEW=(9,12,1)
FEE=4
def pack(kind,role,amount):
    return bytes((kind,*role,1,amount)).hex()
def from_hex(raw):
    return bytes.fromhex(raw) if isinstance(raw,str) else b''
def closed(raw,amount):
    return raw==pack(4,OLD,amount)
def performed(raw,role):
    return isinstance(raw,str) and bytes.fromhex(raw)==bytes((1,*role,0,72 if role==OLD else 104))
def quote(amount):
    return pack(0x57,OLD,amount)
def grant():
    return pack(0x56,NEW,FEE)
