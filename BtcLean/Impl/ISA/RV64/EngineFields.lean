import BtcLean.Impl.ISA.RV64.EngineClear

/-!
  # Setting the first fields in the RV64 Go engine

  The constructor reads the live barrier flag before installing the
  two cache pointers. With the barrier off it writes exactly four fields.

  Checked claims:
  * The flags, caches and input amount come from the original arguments.
  * The stores preserve separate input slots and all other disjoint reads.
  * Reloading the flags yields the low 32 bits of the argument.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r args : Nat → Word} {m heap : Memory}
  {sp vm script len cap : Word}

/-- The exact effect of initializing the flags, cache pointers and amount. -/
def fields (m : Memory) (vm : Word) (args : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 4 m (vm + 0) (((args 15).truncate 32).zeroExtend 64))
    (vm + 88) (args 16)) (vm + 96) (args 17)) (vm + 416) (args 8)

private theorem unsigned {a v : Word}
    (eq : (readLE m a 4).truncate 32 = v.truncate 32) :
    readLE m a 4 = (v.truncate 32).zeroExtend 64 := by
  rw [← eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low : i < 32
  · simp [low, hi]
  simp only [readLE]
  interval_cases i <;> simp

/-- A store sequence separated from the stack preserves the argument
at a given word offset in the constructor frame. -/
theorem readSpill {bytes : Nat} {off : Word}
    (frame : Framed m heap vm bytes)
    (stack : DisjointRead vm bytes sp 296) (fits : off.toNat + 8 ≤ 296) :
    readLE heap (sp + off) 8 = readLE m (sp + off) 8 :=
  frame _ _ (by simpa using stack.field off.toNat 8 fits)

/-- After stores confined to a separate object the next checked block
can use the same constructor image. -/
theorem continueWrite {bytes : Nat} {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (safe : DisjointRead vm bytes btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (frame : Framed m heap vm bytes)
    (run : Mapped btcdRV64NewEngineBase btcdRV64NewEngine heap →
      Framed m heap vm bytes → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

/-- Check the next constructor block using the image preserved by
the last store inside the given object. -/
scoped macro "rv_engine_store " mapped:ident safe:ident : tactic =>
  `(tactic|
    (apply continueWrite $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro live written
     rv_block live))

/-- With the barrier off, the four initialization stores consume the
original arguments, preserve SP and g, and leave the engine in X5. -/
theorem install (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead vm 440 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (stack : DisjointRead vm 440 sp 296)
    (flag : DisjointRead vm 440 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (frame : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (aligned : vm.toNat % 8 = 0)
    (saved : Spills m sp args script len cap) (rsp : r 2 = sp) (dst : r 5 = vm) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 300, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 374 ∧ t.regs 5 = vm ∧
      t.regs 6 = ((args 15).truncate 32).zeroExtend 64 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.mem = fields m vm args) := by
  rv_block mapped
  simp only [rsp, dst]
  refine ⟨Spend.rvSlot frame top (by decide) (by decide) (by decide), ?_⟩
  erw [unsigned saved.flags]
  refine ⟨?_, ?_⟩
  · simpa using Spend.rvSlot (off := 0) (n := 4) write aligned (by decide) (by decide) (by decide)
  apply continueWrite mapped safe
  · intro a n away
    exact DisjointRead.read_store (fun j hj => le_trans (by decide : 4 ≤ 440) (away j hj)) _ _
  intro current written
  rv_block current
  refine ⟨barrier, ?_⟩
  erw [written _ _ flag, disabled]
  rw [ite_eq_right (by decide)]
  rv_block current
  simp only [rsp]
  iterate 2 refine ⟨Spend.rvSlot frame top (by decide) (by decide) (by decide), ?_⟩
  rw [readSpill (off := 264) written stack (by decide),
    readSpill (off := 256) written stack (by decide)]
  have hash : readLE m (sp + 264) 8 = args 17 := saved.hashCache
  have sig : readLE m (sp + 256) 8 = args 16 := saved.sigCache
  rw [hash, sig]
  rv_block current
  simp only [dst, store64]
  iterate 2
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_engine_store mapped safe
    simp (config := { failIfUnchanged := false }) only [dst, store64, rsp]
  rename_i image full
  refine ⟨Spend.rvSlot frame top (by decide) (by decide) (by decide), ?_⟩
  have amount : readLE m (sp + 272) 8 = args 8 := saved.amount
  rw [readSpill (off := 272) full stack (by decide), amount]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, dst, rfl, rsp, rfl, by simp [fields]⟩

/-- The outgoing argument slots are scratch space. Retaining the link
and the input slots suffices to recover the original arguments. -/
theorem Spills.transfer (saved : Spills m sp args script len cap)
    (keep : ∀ (off : Word) (n : Nat), off.toNat + n ≤ 296 →
      (off.toNat + n ≤ 8 ∨ 72 ≤ off.toNat ∧ off.toNat + n ≤ 128 ∨ 208 ≤ off.toNat) →
      readLE heap (sp + off) n = readLE m (sp + off) n) :
    Spills heap sp args script len cap := by
  constructor <;> simp (disch := decide) only [keep]
  exacts [saved.link, saved.length, saved.capacity, saved.offset, saved.ptr, saved.pk,
    saved.pkLength, saved.pkCap, saved.tx, saved.index, saved.flags, saved.sigCache,
    saved.hashCache, saved.amount, saved.itab, saved.fetcher]

/-- Writes on the separated engine preserve the constructor spills. -/
theorem Spills.afterEngine (saved : Spills m sp args script len cap)
    (stack : DisjointRead vm 440 sp 296) (frame : Framed m heap vm 440) :
    Spills heap sp args script len cap := by
  apply saved.transfer
  intro off n fits _
  exact frame _ _ (by simpa using stack.field off.toNat n fits)

/-- Setting the fields changes no byte outside the engine. -/
theorem fields_framed (m : Memory) (vm : Word) (args : Nat → Word) :
    Framed m (fields m vm args) vm 440 := by
  unfold fields
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The engine contains the low 32 bits of the flag argument. -/
theorem fields_flags (m : Memory) (vm : Word) (args : Nat → Word) :
    readLE (fields m vm args) vm 4 = ((args 15).truncate 32).zeroExtend 64 := by
  apply unsigned
  suffices h : (readLE (fields m vm args) (vm + 0) 4).truncate 32 = (args 15).truncate 32 by
    simpa using h
  simp (disch := decide) only [fields, DisjointRead.read_field, readLE_store32]
  simp

end BtcLean.Impl.ISA.RV64.NewEngine
