import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.Served

/-!
  # The assertion cache during a checked run on RV64

  Most contracts say only which bytes in use a call leaves alone. The records
  of the Go runtime are not among them. The segwit signature hash relies on
  the assertion cache in these records, so its caller has to know that the
  cache is still valid.

  Checked claims:
  * If checked code cannot write the records and every reply of the library
    keeps the cache valid, the cache is valid at the end of every run.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- Only the runtime writes its records, and it keeps the assertion cache
valid. -/
structure SteadyCache (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- Checked code cannot write the records. -/
  records : ∀ x, H.records x → ¬p.writable x
  /-- Every reply keeps the cache valid. -/
  reply : ∀ s t, lib.ready s → lib.reply s t → writerAssert.Cached p H s.mem →
    writerAssert.Cached p H t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {s t : State} {post : State → Prop}

/-- A store leaves the bytes that it may not write alone. -/
private theorem store_spares {m : Memory} {a v x : Word} {n : Nat}
    (access : DataAccess p.writable a n) (no : ¬p.writable x) : storeLE n m a v x = m x := by
  unfold storeLE
  refine ite_eq_right fun inside => no ?_
  have at_ := access.2.2 _ inside
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at at_

/-- A checked step changes only bytes that it may write. -/
theorem CheckedStep.spares (h : CheckedStep p s t) {x : Word} (no : ¬p.writable x) :
    t.mem x = s.mem x := by
  obtain ⟨-, op, n, -, -, allowed, rfl⟩ := h
  cases op <;> first
    | rfl
    | exact store_spares allowed no

/-- The cache is valid at the end of a run if it is valid at its start. -/
theorem SteadyCache.served (steady : SteadyCache p lib H) (run : Served p lib post s)
    (cached : writerAssert.Cached p H s.mem) :
    Served p lib (fun t => post t ∧ writerAssert.Cached p H t.mem) s := by
  refine run (fun s => writerAssert.Cached p H s.mem →
    Served p lib (fun t => post t ∧ writerAssert.Cached p H t.mem) s)
    (fun s done cached => .done ⟨done, cached⟩) (fun s t path next cached => .code path (next ?_))
    (fun s ready some next cached => .call ready some fun t reply =>
      next t reply (steady.reply s t ready reply cached)) cached
  refine cached.same fun x mine => ?_
  clear next
  induction path with
  | refl => rfl
  | tail _ step ih => exact (step.spares (steady.records x mine)).trans ih

end BtcLean.Impl.ISA.RV64
