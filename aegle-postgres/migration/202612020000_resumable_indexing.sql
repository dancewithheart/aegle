-- Rows produced from one top-level source module carry its key, so that a
-- module can be replaced atomically when it is re-indexed.
ALTER TABLE library_items ADD COLUMN source_module text;
ALTER TABLE exports       ADD COLUMN source_module text;

CREATE INDEX ON library_items (source_module);
CREATE INDEX ON exports       (source_module);

-- One row per completely indexed source module. Written in the same
-- transaction as the module's library items and exports.
CREATE TABLE indexed_modules (
    source_module        text              PRIMARY KEY, -- "<library>;<top-level module>"
    fingerprint          text              NOT NULL,
    indexed_at           timestamptz       NOT NULL DEFAULT now()
);

-- Settings that affect every module. Resuming requires them to be unchanged.
CREATE TABLE index_settings (
    id                   boolean           PRIMARY KEY DEFAULT TRUE CHECK (id),
    settings             text              NOT NULL
);
