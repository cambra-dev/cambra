// An operator's family: the coloured square at the left of its box's header.
//
// The table is keyed by the operator's kind as the wire labels it, which is the
// interpreter's type name (`short_type_name` in
// `src/interpreter/tile_operators/mod.rs`). The interpreter knows what each
// operator does and the frontend only knows its name, so a kind this table does
// not list falls to `other`, and the key names every kind it drew there.
// `family.test.ts` holds the table against every kind the gallery programs draw.

/** The families, in the key's order, with what the key says each is. */
export const FAMILIES = [
  ["source", "source"],
  ["map", "map"],
  ["reshape", "reshape (zip, wrap, re-key)"],
  ["aggregate", "aggregate"],
  ["store", "store, loop or transaction"],
  ["sink", "sink"],
  ["other", "other"],
] as const;

export type Family = (typeof FAMILIES)[number][0];

/** Each kind's family, `other` included where that is the kind's place. */
export const FAMILY_OF_KIND: Readonly<Record<string, Family>> = {
  IterateExtent: "source",
  Constant: "source",
  MapResultWithSource: "source",
  MapResult: "map",
  SelectField: "map",
  MapResultToConst: "map",
  Filter: "map",
  Restrict: "map",
  VariantProject: "map",
  VariantIs: "map",
  Lookup: "map",
  CheckedLookup: "map",
  Zip: "reshape",
  Converse: "reshape",
  Uncurry: "reshape",
  MapDomain: "reshape",
  RecordWrap: "reshape",
  VariantWrap: "reshape",
  MakeRecord: "reshape",
  UnionOperator: "reshape",
  FlattenTupleDomain: "reshape",
  PermuteRecordDomain: "reshape",
  Product: "reshape",
  Aggregate: "aggregate",
  ExtractAggregate: "aggregate",
  MapAggregate: "aggregate",
  MapExtractAggregate: "aggregate",
  ExtractFinal: "aggregate",
  InductionDriver: "store",
  InductionStore: "store",
  StoreFinalRead: "store",
  StoreDenseRead: "store",
  StoreValueStream: "store",
  FanOutSlot: "other",
  Finished: "store",
  ReplyRead: "store",
  TransactDriver: "store",
  TransactWriter: "store",
  CommitOperator: "store",
  Sink: "sink",
  Memo: "other",
};

/** The kind of the operator a box labels `label`: the label before any `(`. */
export const kindOf = (label: string): string => label.split("(")[0];

/** The family of the operator a box labels `label`. */
export function familyOf(label: string): Family {
  return FAMILY_OF_KIND[kindOf(label)] ?? "other";
}
