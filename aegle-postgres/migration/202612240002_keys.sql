-- Foreign keys, and an index on every column that refers to another table or
-- that a query compares for equality.

-- Checked at commit: a module's rows are written before the module is recorded.
-- module_metadata and module_problems may describe modules not yet indexed.
ALTER TABLE library_items
  DROP CONSTRAINT IF EXISTS library_items_source_module_fkey,
  ADD CONSTRAINT library_items_source_module_fkey FOREIGN KEY (source_module)
    REFERENCES indexed_modules DEFERRABLE INITIALLY DEFERRED;
ALTER TABLE exports
  DROP CONSTRAINT IF EXISTS exports_source_module_fkey,
  ADD CONSTRAINT exports_source_module_fkey FOREIGN KEY (source_module)
    REFERENCES indexed_modules DEFERRABLE INITIALLY DEFERRED;

-- These refer to library_items.canonical_name, which is not unique (overloaded
-- record constructors), so they cannot be declared as foreign keys.
CREATE INDEX IF NOT EXISTS library_items_copy_of_idx ON library_items USING hash (copy_of);
CREATE INDEX IF NOT EXISTS exports_canonical_name_idx ON exports USING hash (canonical_name);
CREATE INDEX IF NOT EXISTS exports_qual_canonical_name_idx ON exports_qual USING hash (canonical_name);
CREATE INDEX IF NOT EXISTS exports_unqual_canonical_name_idx ON exports_unqual USING hash (canonical_name);

-- Lookup by exported name, by name without the library, and by last component.
CREATE INDEX IF NOT EXISTS exports_export_as_qual__idx ON exports USING hash (export_as_qual_);
CREATE INDEX IF NOT EXISTS exports_export_as_unqual_idx ON exports USING hash (export_as_unqual);
CREATE INDEX IF NOT EXISTS library_items_qualified_name_idx
  ON library_items USING hash (split_part(canonical_name, ';', 2));
CREATE INDEX IF NOT EXISTS library_items_short_name_idx
  ON library_items USING hash (substring(canonical_name FROM '[^.]*$'));

-- All rows of one library.
CREATE INDEX IF NOT EXISTS library_items_library_idx ON library_items (split_part(source_module, ';', 1));
CREATE INDEX IF NOT EXISTS exports_library_idx ON exports (split_part(source_module, ';', 1));
CREATE INDEX IF NOT EXISTS indexed_modules_library_idx ON indexed_modules (split_part(source_module, ';', 1));
CREATE INDEX IF NOT EXISTS module_metadata_library_idx ON module_metadata (split_part(source_module, ';', 1));
CREATE INDEX IF NOT EXISTS module_problems_library_idx ON module_problems (split_part(source_module, ';', 1));

ANALYZE library_items, exports, exports_qual, exports_unqual, indexed_modules, module_metadata, module_problems;
