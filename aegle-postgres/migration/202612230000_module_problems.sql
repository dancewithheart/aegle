-- Modules that the indexer could not index, and why. Every run tries them again.
CREATE TABLE module_problems (
    source_module        text              PRIMARY KEY, -- "<library>;<top-level module>"
    kind                 text              NOT NULL,    -- failed, timed-out, blocked
    phase                text              NOT NULL,    -- collect, translate
    detail               text              NOT NULL,
    recorded_at          timestamptz       NOT NULL DEFAULT now()
);
