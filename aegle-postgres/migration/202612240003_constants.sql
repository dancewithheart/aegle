-- The constants that a statement mentions, written Module.name, so that the
-- users of a definition are found through an index. NULL: not computed yet;
-- the next indexing run fills it in.
ALTER TABLE library_items ADD COLUMN IF NOT EXISTS constants text[];
CREATE INDEX IF NOT EXISTS library_items_constants_idx ON library_items USING gin (constants);
CREATE INDEX IF NOT EXISTS library_items_no_constants_idx ON library_items (id) WHERE constants IS NULL;
