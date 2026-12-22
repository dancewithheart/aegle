-- What the indexer has collected from each top-level source module. The text
-- is opaque to the database. It lets an unchanged module skip collection.
CREATE TABLE module_metadata (
    source_module        text              PRIMARY KEY, -- "<library>;<top-level module>"
    metadata             text              NOT NULL
);

-- A row means that the library has been completely indexed at least once.
-- 'complete' refers to the last run.
CREATE TABLE indexed_libraries (
    library              text              PRIMARY KEY,
    complete             boolean           NOT NULL
);

-- 'cleaned_up_at' is set in the same transaction as the final deletion of
-- obsolete modules and the view refresh. NULL: the last run did not finish.
CREATE TABLE index_run (
    id                   boolean           PRIMARY KEY DEFAULT TRUE CHECK (id),
    cleaned_up_at        timestamptz
);

-- Libraries of an earlier index may have completed. Protect them from removal.
INSERT INTO indexed_libraries (library, complete)
SELECT DISTINCT split_part(source_module, ';', 1), FALSE FROM indexed_modules;
