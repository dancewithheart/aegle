-- The definition that a module application copied to make an item. NULL for
-- definitions that are not copies, and for rows indexed before this column.
ALTER TABLE library_items ADD COLUMN copy_of text;
