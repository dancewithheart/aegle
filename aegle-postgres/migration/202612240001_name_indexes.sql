-- Searches by the parts of a name between underscores, and by the full name.
CREATE INDEX IF NOT EXISTS exports_name_parts_idx
  ON exports USING gin (string_to_array(export_as_unqual, '_'));
CREATE INDEX IF NOT EXISTS library_items_name_parts_idx
  ON library_items USING gin (string_to_array(substring(canonical_name FROM '[^.]*$'), '_'));
-- A hash index has no limit on the length of a name.
CREATE INDEX IF NOT EXISTS library_items_canonical_name_idx
  ON library_items USING hash (canonical_name);
-- The table is small, but its statements are stored outside it. Without this
-- setting PostgreSQL underestimates the cost of reading them and scans alone.
ALTER TABLE library_items SET (parallel_workers = 4);
