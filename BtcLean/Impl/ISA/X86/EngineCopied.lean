import BtcLean.Impl.ISA.X86.EngineSuccess

/-!
  # The arguments of the x86-64 output lookup

  NewEngine copies the transaction into the engine and stores the input index.
  The registers that it uses for this still hold the arguments when it calls the
  output lookup.

  Checked claims:
  * After the copy the constructor is ready, RAX holds the transaction and RDX
    holds the index of the input.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Allocated txCopy txCopy_framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory} {r : Nat → Word}
  {sp fs vm pair script len cap main alt : Word} {s : State}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem source {off : Word} (src : Transaction p live sp (r 7))
    (keep : Preserved live sp 296 m heap) (stores : Framed heap out vm 440)
    (sep : DisjointRead vm 440 (r 7) 64) (fits : off.toNat + 8 ≤ 64) :
    readLE out (r 7 + off) 8 = readLE m (r 7 + off) 8 := by
  have field : Span live (r 7 + off) 8 := by simpa using src.2.1.field off.toNat 8 fits
  have apart : DisjointRead sp 296 (r 7 + off) 8 := by
    simpa using src.2.2.field off.toNat 8 fits
  exact (stores _ _ (by simpa using sep.field off.toNat 8 fits)).trans (keep _ _ field apart)

/-- The constructor is ready for its test of the program pointer, and two
registers hold the arguments of the output lookup. -/
def ReadyToLook (model : Memory) (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  ReadyWith model p live sp fs vm pair m r script len cap main alt s ∧
    s.regs 0 = r 7 ∧ s.regs 2 = r 6

/-- The constructor copies the transaction and stores the index. -/
theorem AtCopyWith.looks (h : AtCopyWith model p live sp fs vm pair m r script len cap main alt s)
    (env : Setup p live sp m) (src : Transaction p live sp (r 7)) :
    CheckedArrives p s (ReadyToLook (storeLE 8 (txCopy m model vm (r 7)) (vm + 72) (r 6))
      p live sp fs vm pair m r script len cap main alt) := by
  obtain ⟨_, rs, fl, heap, tls⟩ := s
  obtain ⟨rfl, top, base, thread, rfl, lo, hi, ptr, dst, first, second, data⟩ := h
  dsimp only at top base thread lo hi ptr dst data
  have ready := env.after data.kept
  have mapped := ready.engine.1
  have ex := ready.engine.2.1
  have safe := data.engine.apart env.engine.2.2.1
  have sep := data.engine.apart src.2.1
  have write : UserSpan p.writable vm 440 := data.engine.2.1
  have initial : Framed heap heap vm 440 := fun _ _ _ => rfl
  have copied := data.written (txCopy_framed m heap vm (r 7)) (data.bytes.transaction m (r 7))
  obtain ⟨low, ⟨_, regs, fl', _, tls⟩, run, rfl, top', base', thread', rfl, lo', hi', ptr', tx,
      rfl⟩ :
      CheckedArrives p ⟨btcdAMD64NewEngineBase + 2005, rs, fl, heap, tls⟩ fun t =>
        t.pc = btcdAMD64NewEngineBase + 2051 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = rs 5 ∧
        t.regs 14 = rs 14 ∧ t.fsBase = tls ∧ t.regs 46 = rs 46 ∧ t.regs 47 = rs 47 ∧
        t.regs 3 = rs 3 ∧ t.regs 0 = r 7 ∧ t.mem = txCopy m heap vm (r 7) := by
    x86_block mapped
    simp only [zeroAdd, addZero, top, dst, BitVec.add_assoc, BitVec.reduceAdd, data.saved.tx]
    refine ⟨Spend.xSlot env.read (by decide), ?_⟩
    refine ⟨by simpa using src.1.field 0 16 (by decide), Spend.xSlot write (by decide), ?_⟩
    have head : readLE heap (r 7) 8 = readLE m (r 7) 8 := by
      simpa using source (off := 0) src data.kept initial sep (by decide)
    rw [head, source src data.kept initial sep (by decide)]
    iterate 3
      apply continueWrite mapped safe
      · exact Framed.write (by decide) (Framed.write (by decide) (by assumption))
      intro image stores
      x86_block image
      simp only [zeroAdd, dst, BitVec.add_assoc, BitVec.reduceAdd]
      refine ⟨Spend.xSlot src.1 (by decide), Spend.xSlot write (by decide), ?_⟩
      rw [source src data.kept stores sep (by decide), source src data.kept stores sep (by decide)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [txCopy]⟩
  dsimp only at top' base' thread' lo' hi' ptr' tx
  have code := (env.after copied.kept).engine.1
  suffices tail : CheckedArrives p ⟨btcdAMD64NewEngineBase + 2051, regs, fl',
      txCopy m heap vm (r 7), tls⟩ (ReadyToLook
        (storeLE 8 (txCopy m model vm (r 7)) (vm + 72) (r 6)) p live sp tls vm pair m r script len
        cap main alt) by
    obtain ⟨-, t, more, done⟩ := tail
    exact ⟨low, t, run.trans more, done⟩
  x86_block code
  simp only [zeroAdd, top', ptr', ptr, BitVec.add_assoc, BitVec.reduceAdd, copied.saved.index]
  refine ⟨Spend.xSlot env.read (by decide), Spend.xSlot write (by decide), by dsimp only; decide, _,
    .refl, ⟨rfl, top', base'.trans base, thread'.trans thread, rfl, lo'.trans lo, hi'.trans hi,
      ptr'.trans ptr, first, second, ?_⟩, tx, rfl⟩
  exact copied.written (Framed.write (by decide) (fun _ _ _ => rfl))
    (copied.bytes.store 8 (vm + 72) (r 6))

end BtcLean.Impl.ISA.X86.NewEngine
