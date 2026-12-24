import BtcLean.Impl.ISA.RV64.LegacyEnv
import BtcLean.Impl.ISA.RV64.SegwitAmount
import BtcLean.Impl.ISA.RV64.SegwitCopy
import BtcLean.Impl.ISA.RV64.SegwitSingle

/-!
  # The nested DoubleHashRaw call of the btcd BIP143 serializer on RV64

  For the hash type SINGLE the serializer hashes one output while its own
  digest is still open. The nested call runs below the frame of the
  serializer. It reads the closure in this frame, so the closure counts as an
  input of the call.

  Checked claims:
  * The nested call leaves the double hash of the output in the frame, and it
    keeps the message, the objects and the known fields.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a q link : Word}
  {depth e fee cost size i : Nat} {I J : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s u : State} {post : State → Prop} {A : StackArea}

/-- The state after a step, at an offset from the entry of the serializer. -/
local notation "Stage'" => Stage p H sp g tab d depth I start first o z

/-- Linked code stays linked for a callee with more inputs. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Linked.widen {t : Word × Array (BitVec 8)}
    (h : Linked p I start t) (f : GoFrame p H A g I start m) :
    Linked p (fun x => I x ∨ J x) m t :=
  ⟨h.1, h.2.1.mono fun _ => .inl, h.now f⟩

/-- Constants stay constant for a callee with more inputs. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Constant.widen {t : Word × Array (BitVec 8)}
    (h : Constant p I start t) (f : GoFrame p H A g I start m) :
    Constant p (fun x => I x ∨ J x) m t :=
  ⟨h.1, h.2.1.mono fun _ => .inl, h.now f⟩

/-- The output that the hash type SINGLE selects. -/
def chosen (start : Memory) (v : Args) (i : Nat) : List UInt8 :=
  Codec.encode (TxRead.output start (TxRead.entry start (v.tx + 32) i))

/-- The encoding of an output with a short script is short. -/
private theorem output_small {q : Word} (short : TxRead.count m (q + 8) < 2 ^ 60) :
    (Codec.encode (TxRead.output m q)).length < 2 ^ 61 := by
  obtain ⟨out, same⟩ : ∃ out, out = TxRead.output m q := ⟨_, rfl⟩
  have size : out.scriptPubKey.code.val.length = TxRead.count m (q + 8) := by
    rw [same]
    exact List.length_ofFn
  have eight : (Codec.encode out.value).length = 8 := rfl
  have nine := CompactSize.encode_length_le (UInt64.ofNat out.scriptPubKey.code.val.length)
  rw [← same]
  change (Codec.encode out.value ++ Codec.encode out.scriptPubKey).length < _
  rw [← Script.Sighash.serializeScriptCode_eq_encode, Script.Sighash.serializeScriptCode,
    List.length_append, List.length_append, eight]
  omega

/-- The nested call returns the hash of the selected output. -/
theorem Stage.nested (h : Stage' a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i)
    (at_ : Enters btcdRV64DoubleHashRawBase (here + 1000) sp g s.mem u)
    (a0 : u.regs 10 = sp + 152) (codeAt : (152, 8, btcdRV64WitnessSingleOutputFuncBase) ∈ l)
    (txAt : (160, 8, v.tx) ∈ l) (indexAt : (168, 8, v.index) ∈ l)
    (inside : i < TxRead.count start (v.tx + 32))
    (short : TxRead.count start (TxRead.entry start (v.tx + 32) i + 8) < 2 ^ 60)
    (room : cost + (H.charge 120 + fee + fee + fee) ≤ H.room first) (avoid : Avoid l [(8, 40)])
    (next : ∀ t, Stage' (here + 1000) l (cost + (H.charge 120 + fee + fee + fee)) size msg t →
      ShaReply.argument t.mem (sp + 8) 32 = Sha256.sha256d (chosen start v i) →
      H.Grown (H.charge 120 + fee + fee + fee) s.mem t.mem →
      Served p lib post t) : Served p lib post u := by
  obtain ⟨upc, u1, u2, u27, um⟩ := at_
  have nest := env.nested
  have frame := h.seat.frame
  have low := frame.held.deep
  dsimp only at low
  obtain ⟨b, base⟩ : ∃ b, b = sp - word 104 := ⟨_, rfl⟩
  have num : b.toNat = sp.toNat - 104 := by rw [base]; exact StackArea.below_nat (by omega)
  have stack : sp = b + 104 := by rw [base]; exact (BitVec.sub_add_cancel _ _).symm
  let J : Word → Prop := fun x => (x - (sp + 152)).toNat < 24
  have spanJ : Span J (sp + 152) 24 := by
    refine ⟨(frame.held.high frame.held.read (off := 152) (n := 24) (by decide : 152 + 24 ≤ 224)).1,
      fun j hj => ?_⟩
    change (sp + 152 + BitVec.ofNat 64 j - (sp + 152)).toNat < 24
    rw [BitVec.add_comm (sp + 152), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  have below := frame.callee (k := 104) (d := depth - 104) (top := 152) (by dsimp only; omega)
    (by decide : 152 ≤ 104 + 224) rfl
  have away : ∀ x, J x → ((StackArea.mk sp depth 224).callee 104 (depth - 104) 152).Off x := by
    intro x near
    change depth - 104 + 152 ≤ (x - (sp - word 104 - word (depth - 104))).toNat
    change (x - (sp + 152)).toNat < 24 at near
    have top := (frame.held.base frame.held.write).1
    dsimp only at top
    have lx := x.isLt
    have n1 : (sp - word 104 - word (depth - 104)).toNat = sp.toNat - 104 - (depth - 104) := by
      rw [StackArea.below_nat (by rw [StackArea.below_nat (by omega)]; omega),
        StackArea.below_nat (by omega)]
    have n2 : (sp + 152).toNat = sp.toNat + 152 := by
      rw [BitVec.toNat_add]
      change (sp.toNat + 152) % 2 ^ 64 = _
      omega
    rw [BitVec.toNat_sub, n2] at near
    rw [BitVec.toNat_sub, n1]
    omega
  have safeJ : ∀ x, J x → H.Safe ((StackArea.mk sp depth 224).callee 104 (depth - 104) 152).sp
      s.mem x := by
    intro x near
    have safe := (frame.slot (off := 152) (k := 24) (by decide : 152 + 24 ≤ 224)).2 _ near
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm] at safe
    dsimp only at safe
    rw [show sp + word 152 = sp + 152 from rfl, BitVec.sub_add_cancel] at safe
    exact frame.held.safe safe (by dsimp only; omega)
  have inner := below.rebase.protect away safeJ
  change GoFrame p H ⟨sp - word 104, depth - 104, 152⟩ g (fun x => I x ∨ J x) s.mem s.mem at inner
  rw [← base] at inner
  have same : ∀ x, (p.readable x ∧ I x) → s.mem x = start x := fun x mem => frame.same x mem.2
  have spans : TxRead.Spans (fun x => p.readable x ∧ (I x ∨ J x)) s.mem v.tx :=
    Legacy.spans_mono (fun _ h => ⟨h.1, .inl h.2⟩) (env.tx.kept same)
  have lined := Legacy.aligned_after same env.tx env.lined
  have countAt : TxRead.count s.mem (v.tx + 32) = TxRead.count start (v.tx + 32) := by
    rw [TxRead.count, TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (frame.read (env.header 40 8 (by decide) (.inr rfl) rfl).2)
  have rowAt : TxRead.entry s.mem (v.tx + 32) i = TxRead.entry start (v.tx + 32) i := by
    rw [TxRead.entry, TxRead.entry, show readLE s.mem (v.tx + 32) 8 = _ from
      frame.read (env.header 32 8 (by decide) (.inr rfl) rfl).2]
    exact frame.read ((env.tx.outs.field (8 * i) 8 (by omega)).mono fun _ h => h.2)
  have record := env.tx.output i inside
  have lenAt : TxRead.count s.mem (TxRead.entry start (v.tx + 32) i + 8) =
      TxRead.count start (TxRead.entry start (v.tx + 32) i + 8) := by
    rw [TxRead.count, TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (frame.read ((record.field 16 8 (by decide)).mono fun _ h => h.2))
  have bytes : TxRead.output s.mem (TxRead.entry start (v.tx + 32) i) =
      TxRead.output start (TxRead.entry start (v.tx + 32) i) :=
    TxRead.output_kept same record (env.tx.lock i inside)
  have captured : (sp + 152).toNat % 8 = 0 ∧ Span p.readable (sp + 152) 24 ∧
      Span (fun x => I x ∨ J x) (sp + 152) 24 :=
    ⟨(h.seat.get (q := 152) (k := 8) (by decide)).1,
      frame.held.high frame.held.read (off := 152) (by decide : 152 + 24 ≤ 224),
      spanJ.mono fun _ => .inr⟩
  have serial := SegwitOutput.serializes (depth := depth - 104) (i := i)
    (fun t mem => (env.output t mem).widen (J := J) frame) env.wire (by omega) captured
    ((congrArg (readLE s.mem · 8) (BitVec.add_assoc sp 152 8)).trans (h.seat.holds _ txAt))
    ((congrArg (readLE s.mem · 8) (BitVec.add_assoc sp 152 16)).trans
      ((h.seat.holds _ indexAt).trans env.index.1)) spans lined (by rwa [countAt])
    (by rw [rowAt, lenAt]; exact short)
  rw [rowAt, bytes] at serial
  have even : btcdRV64WitnessSingleOutputFuncBase &&& ~~~1 =
      btcdRV64WitnessSingleOutputFuncBase := by decide
  have small : (chosen start v i).length < 2 ^ 61 := output_small short
  have code' : readLE s.mem (sp + 152) 8 = btcdRV64WitnessSingleOutputFuncBase :=
    h.seat.holds _ codeAt
  have arg : (sp + 152).toNat % 8 = 0 ∧ Span p.readable (sp + 152) 8 ∧
      Span (fun x => I x ∨ J x) (sp + 152) 8 :=
    ⟨captured.1, by simpa using captured.2.1.field 0 8 (by decide),
      by simpa using captured.2.2.field 0 8 (by decide)⟩
  have um' : u.mem = s.mem := um
  refine .bind (HashDriver.run (bytes := chosen start v i) (more := fee)
    (f := btcdRV64WitnessSingleOutputFuncBase) (sp := b) (depth := depth - 104) (start := s.mem)
    (I := fun x => I x ∨ J x) (fun t mem => (env.driver t mem).widen frame)
    (fun t mem => (env.tables t mem).widen frame) (by rw [um']; exact inner) upc (u2.trans stack)
    u27
    (by rw [← stack, num]; omega) (by rw [u1]; decide) (by rw [um']; exact h.seat.cached) env.makes
    env.sha (by omega) (by rw [a0]; exact arg)
    (by rw [a0]; exact code') even (by rw [a0]; exact serial) small
    (by rw [um']; have := h.seat.effect.grown.room; omega))
    fun t ⟨tpc, t2, t27, result, effect⟩ => ?_
  rw [um'] at effect
  have lifted : GoEffect p writerAssert H sp [(sp + word 8, 40)]
      (H.charge 120 + fee + fee + fee) s.mem t.mem := by
    refine frame.lift (k := 104) (by dsimp only; omega) (by rw [← base]; exact effect)
      fun r mem => ?_
    simp only [HashDriver.area, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl (by rw [← base]; exact .refl _)
    refine .inr ⟨_, List.mem_singleton_self _, ?_⟩
    rw [show b + 112 = sp + word 8 by rw [stack, BitVec.add_assoc]; rfl]
    exact .refl _
  refine next t (h.move lifted (.single (h.slot (by decide : 8 + 40 ≤ 224)))
    (h.seat.local (rs := [(8, 40)]) lifted avoid (by decide)) ⟨tpc.trans u1, t2.trans u2, t27⟩
    h.short) ?_
    lifted.grown
  rw [show sp + 8 = b + 112 by rw [stack, BitVec.add_assoc]; rfl]
  exact result

end BtcLean.Impl.ISA.RV64.Segwit
