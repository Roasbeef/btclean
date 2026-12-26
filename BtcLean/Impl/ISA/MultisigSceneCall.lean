import BtcLean.Impl.ISA.MultisigScene

/-!
  # An example call of btcd's opcodeCheckMultiSig

  The operands can be any lists of bytes. The operand `i`, counted from the
  extra item, lies at the offset `32768 + 1024 * i` above the engine.

  Checked claims:
  * The call has the layout of the example memory.
-/

namespace BtcLean.Impl.ISA.Multisig.Scene

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)

/-- The operand `i` with the given bytes. -/
def item (i : Nat) (bytes : List UInt8) : Item := ⟨spot (0x8000 + 1024 * i), 1024, bytes⟩

/-- The call with these operands. -/
def call (thread back outer : Word) (below ops : Nat) (dummy need total : List UInt8)
    (sigs keys : List (List UInt8)) : Call where
  thread := thread
  back := back
  outer := outer
  vm := spot 0
  main := spot 488
  below := below
  ops := ops
  witness := false
  dummy := item 0 dummy
  sigs := sigs.mapIdx fun i => item (i + 1)
  need := item (sigs.length + 1) need
  keys := keys.mapIdx fun i => item (sigs.length + 2 + i)
  total := item (sigs.length + 2 + keys.length) total

/-- The only script lies at `text`, and the code starts at `sep`. -/
def cursor (text : Word) (cap sep : Nat) : Cursor := ⟨spot 440, 1, 0, text, cap, sep⟩

variable {thread back outer text : Word} {below ops cap sep : Nat} {dummy need total : List UInt8}
  {sigs keys : List (List UInt8)}

/-- The operands in order. -/
theorem call_items : (call thread back outer below ops dummy need total sigs keys).items =
    (dummy :: (sigs ++ need :: (keys ++ [total]))).mapIdx item := by
  simp only [call, Call.items, List.mapIdx_cons, List.mapIdx_append, List.mapIdx_nil]
  simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.zero_add, Nat.reduceAdd]

private theorem bytes_kept (f : Nat → Nat) (l : List (List UInt8)) :
    (l.mapIdx fun i => item (f i)).map Item.bytes = l := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_mapIdx]
  cases l[i]? <;> rfl

/-- The signatures keep their bytes. -/
theorem call_sigs : (call thread back outer below ops dummy need total sigs keys).sigs.map
    Item.bytes = sigs := bytes_kept _ _

/-- The keys keep their bytes. -/
theorem call_keys : (call thread back outer below ops dummy need total sigs keys).keys.map
    Item.bytes = keys := bytes_kept _ _

/-- The call has the layout of the example. -/
theorem call_laid (height : below + (sigs.length + keys.length + 3) ≤ 1000)
    (short : ∀ x ∈ dummy :: (sigs ++ need :: (keys ++ [total])), x.length ≤ 520) :
    Laid (call thread back outer below ops dummy need total sigs keys) (cursor text cap sep) where
  vm := rfl
  main := rfl
  table := ⟨rfl, rfl, rfl⟩
  height := by
    rw [call_items, List.length_mapIdx]
    simp only [List.length_cons, List.length_append, List.length_nil]
    change below + _ ≤ _
    omega
  items i x at_ := by
    rw [call_items, List.getElem?_mapIdx, Option.map_eq_some_iff] at at_
    obtain ⟨bytes, found, rfl⟩ := at_
    exact ⟨rfl, rfl, short bytes (List.mem_of_getElem? found)⟩

end BtcLean.Impl.ISA.Multisig.Scene
