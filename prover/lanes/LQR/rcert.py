# rcert.py (L-QR): certificates are stored as NAME.json or, when large, gzip-compressed as NAME.json.gz.  The certificate of record is the
# UNCOMPRESSED content; its md5 is what the records carry.  path may be given with or without '.gz'.
import gzip, hashlib, json, os
def raw(path):
    if path.endswith('.gz'): return gzip.open(path, 'rb').read()
    if os.path.exists(path): return open(path, 'rb').read()
    return gzip.open(path + '.gz', 'rb').read()
def load(path): return json.loads(raw(path))
def md5(path): return hashlib.md5(raw(path)).hexdigest()
def name(path):
    b = os.path.basename(path); return b[:-3] if b.endswith('.gz') else b
def store(tmp_path, final_json_path, limit=5_000_000):
    """move a freshly exported certificate from the scratch directory into certs/: as NAME.json if small, as NAME.json.gz (and no
    uncompressed copy) if larger than `limit` bytes.  Returns the stored path."""
    import shutil
    if os.path.getsize(tmp_path) > limit:
        with open(tmp_path, 'rb') as f, gzip.open(final_json_path + '.gz', 'wb', compresslevel=6) as g: shutil.copyfileobj(f, g)
        assert md5(final_json_path + '.gz') == hashlib.md5(open(tmp_path, 'rb').read()).hexdigest()
        os.remove(tmp_path)
        if os.path.exists(final_json_path): os.remove(final_json_path)
        return final_json_path + '.gz'
    shutil.move(tmp_path, final_json_path); return final_json_path
