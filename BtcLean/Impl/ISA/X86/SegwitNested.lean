import BtcLean.Impl.ISA.GoNest
import BtcLean.Impl.ISA.RV64.LegacyEnv
import BtcLean.Impl.ISA.X86.SegwitAmount
import BtcLean.Impl.ISA.X86.SegwitCopy
import BtcLean.Impl.ISA.X86.SegwitSingle

/-!
  # The nested DoubleHashRaw call of the btcd BIP143 serializer on x86-64

  For the hash type SINGLE the serializer hashes one output while its own
  digest is still open. The nested call runs below the frame of the
  serializer. It reads the closure in this frame, so the closure counts as an
  input of the call.

  Checked claims:
  * The nested call leaves the double hash of the output in the frame, and it
    keeps the message, the objects and the known fields.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a q : Word}
  {link : Word × Word}
  {depth e fee cost size i : Nat} {I J : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s u : State} {post : State → Prop} {A : StackArea}

/-- The state after a step, at an offset from the entry of the serializer. -/
local notation "Stage'" => Stage p H sp g tab d depth I start first o z

/-- Linked code stays linked for a callee with more inputs. -/
theorem _root_.BtcLean.Impl.ISA.X86.Linked.widen {t : Word × Array (BitVec 8)}
    (h : Linked p I start t) (f : GoFrame p H A g I start m) :
    Linked p (fun x => I x ∨ J x) m t :=
  ⟨h.1, h.2.1.mono fun _ => .inl, h.now f⟩

/-- Constants stay constant for a callee with more inputs. -/
theorem _root_.BtcLean.Impl.ISA.Constant.widenX86 {t : Word × Array (BitVec 8)}
    (h : Constant p I start t) (f : GoFrame p H A g I start m) :
    Constant p (fun x => I x ∨ J x) m t :=
  ⟨h.1, h.2.1.mono fun _ => .inl, h.now f⟩

/-- The nested call returns the hash of the selected output. -/
theorem Stage.nested (h : Stage' a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i)
    (at_ : Enters btcdAMD64DoubleHashRawBase (here + 1243) sp g s.mem u)
    (a0 : u.regs 0 = sp + 128) (codeAt : (128, 8, btcdAMD64WitnessSingleOutputFuncBase) ∈ l)
    (txAt : (136, 8, v.tx) ∈ l) (indexAt : (144, 8, v.index) ∈ l)
    (inside : i < TxRead.count start (v.tx + 32))
    (short : TxRead.count start (TxRead.entry start (v.tx + 32) i + 8) < 2 ^ 60)
    (room : cost + (H.charge 120 + fee + fee + fee) ≤ H.room first) (avoid : Avoids l [(0, 40)])
    (next : ∀ t, Stage' (here + 1243) l (cost + (H.charge 120 + fee + fee + fee)) size msg t →
      ShaReply.argument t.mem sp 32 = Sha256.sha256d (chosen start v i) →
      H.Grown (H.charge 120 + fee + fee + fee) s.mem t.mem →
      Served p lib post t) : Served p lib post u := by
  have nest := env.nested
  have frame := at_.frame h.seat.frame env.push
  have hidden := at_.hidden h.seat.frame env.push
  have seat := h.seat.local (rs := []) hidden (fun q mem => ⟨(avoid q mem).1, fun _ no => by
    cases no⟩) (fun _ no => by cases no)
  have low := frame.held.deep
  dsimp only at low
  obtain ⟨b, base⟩ : ∃ b, b = sp - word 112 := ⟨_, rfl⟩
  have num : b.toNat = sp.toNat - 112 := by rw [base]; exact StackArea.below_nat (by omega)
  have stack : sp = b + 112 := by rw [base]; exact (BitVec.sub_add_cancel _ _).symm
  have entry : sp - 8 = b + 104 := by rw [stack]; bv_decide
  let J : Word → Prop := Near (sp + 128) 24
  have spanJ : Span J (sp + 128) 24 :=
    Near.span (frame.held.high frame.held.read (off := 128) (by decide : 128 + 24 ≤ 208))
  have inner := frame.nest (k := 112) (d := depth - 112) (top := 152) 128 24 (by dsimp only; omega)
    (by decide) (by decide : 128 + 24 ≤ 208) rfl
  change GoFrame p H ⟨sp - word 112, depth - 112, 152⟩ g (fun x => I x ∨ J x) u.mem u.mem at inner
  rw [← base] at inner
  have same : ∀ x, (p.readable x ∧ I x) → u.mem x = start x := fun x mem => frame.same x mem.2
  have spans : TxRead.Spans (fun x => p.readable x ∧ (I x ∨ J x)) u.mem v.tx :=
    RV64.Legacy.spans_mono (fun _ h => ⟨h.1, .inl h.2⟩) (env.tx.kept same)
  have lined := RV64.Legacy.aligned_after same env.tx env.lined
  have countAt : TxRead.count u.mem (v.tx + 32) = TxRead.count start (v.tx + 32) := by
    rw [TxRead.count, TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (frame.read (env.header 40 8 (by decide)).2)
  have rowAt : TxRead.entry u.mem (v.tx + 32) i = TxRead.entry start (v.tx + 32) i := by
    rw [TxRead.entry, TxRead.entry, show readLE u.mem (v.tx + 32) 8 = _ from
      frame.read (env.header 32 8 (by decide)).2]
    exact frame.read ((env.tx.outs.field (8 * i) 8 (by omega)).mono fun _ h => h.2)
  have record := env.tx.output i inside
  have lenAt : TxRead.count u.mem (TxRead.entry start (v.tx + 32) i + 8) =
      TxRead.count start (TxRead.entry start (v.tx + 32) i + 8) := by
    rw [TxRead.count, TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (frame.read ((record.field 16 8 (by decide)).mono fun _ h => h.2))
  have bytes : TxRead.output u.mem (TxRead.entry start (v.tx + 32) i) =
      TxRead.output start (TxRead.entry start (v.tx + 32) i) :=
    TxRead.output_kept same record (env.tx.lock i inside)
  have captured : Span p.readable (sp + 128) 24 ∧ Span (fun x => I x ∨ J x) (sp + 128) 24 :=
    ⟨frame.held.high frame.held.read (off := 128) (by decide : 128 + 24 ≤ 208),
      spanJ.mono fun _ => .inr⟩
  have serial := SegwitOutput.serializes (depth := depth - 120) (i := i)
    (fun t mem => (env.output t mem).widen (J := J) frame) env.user
    (env.wire.widen (fun _ => .inl) fun x mem => frame.same x mem) (by omega) captured
    ((congrArg (readLE u.mem · 8) (BitVec.add_assoc sp 128 8)).trans (seat.holds _ txAt))
    ((congrArg (readLE u.mem · 8) (BitVec.add_assoc sp 128 16)).trans
      ((seat.holds _ indexAt).trans env.index.1)) spans lined (by rwa [countAt])
    (by rw [rowAt, lenAt]; exact short) ((env.full.kept same env.tx).lock i
      (by rwa [countAt])).1
  rw [rowAt, bytes] at serial
  have small : (chosen start v i).length < 2 ^ 61 := output_small short
  have code' : readLE u.mem (sp + 128) 8 = btcdAMD64WitnessSingleOutputFuncBase :=
    seat.holds _ codeAt
  have arg : Span p.readable (sp + 128) 8 ∧ Span (fun x => I x ∨ J x) (sp + 128) 8 :=
    ⟨by simpa using captured.1.field 0 8 (by decide),
      by simpa using captured.2.field 0 8 (by decide)⟩
  have link : readLE u.mem (b + word 104) 8 = here + 1243 := by
    rw [show b + word 104 = sp - 8 from entry.symm, ← at_.1.stack]
    exact at_.link
  refine .bind (HashDriver.run (bytes := chosen start v i) (more := fee) (d := depth - 120)
    (f := btcdAMD64WitnessSingleOutputFuncBase) (sp := b) (depth := depth - 112) (start := u.mem)
    (I := fun x => I x ∨ J x) (fun t mem => (env.driver t mem).widen frame) env.user
    (fun t mem => (env.tables t mem).widenX86 frame) inner (by rw [← entry]; exact at_.1)
    (by rw [← entry, num]; bv_omega) (by rw [link]; decide) seat.cached env.makes
    env.sha (by omega) (by omega) (by rw [a0]; exact arg)
    (by rw [a0]; exact code') (by decide) (by rw [a0]; exact serial) small
    (by have := seat.effect.grown.room; omega))
    fun t ⟨tr, _, result, effect⟩ => ?_
  rw [link, ← stack] at tr
  rw [← stack] at result
  have lifted : GoEffect p writerAssert H sp [(sp, 40)] (H.charge 120 + fee + fee + fee) s.mem
      t.mem := by
    have a := frame.lift (k := 112) (qs := [(sp, 40)]) (by dsimp only; omega)
      (by rw [← base]; exact effect) fun r mem => by
        simp only [HashDriver.area, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact .inl ⟨0, by rw [base]; exact (BitVec.add_zero _).symm, (by decide : 0 + 104 ≤ 112)⟩
        refine .inr ⟨_, List.mem_singleton_self _, ?_⟩
        rw [← stack]
        exact .refl _
    have b := (hidden.mono (qs := [(sp, 40)]) fun _ no => by cases no).trans a
    rwa [Nat.zero_add] at b
  exact next t (h.move lifted (.single (h.low (by decide : 40 ≤ 208)))
    (h.seat.local (rs := [(0, 40)]) (by simpa [word] using lifted) avoid (by decide)) tr
    h.short) result lifted.grown

end BtcLean.Impl.ISA.X86.Segwit
