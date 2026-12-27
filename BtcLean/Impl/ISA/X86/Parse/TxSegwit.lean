import BtcLean.Impl.ISA.RV64.Parse.TxFits
import BtcLean.Impl.ISA.X86.Parse.TxFlag
import BtcLean.Impl.ISA.X86.Parse.TxVectors

/-!
  # The two vectors behind the flags on x86-64

  Checked claims:
  * `txSegwit`: behind nonzero flags the reader takes a vector of inputs and a
    vector of outputs, or throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part copy_slice changes_copy copy_trans)
open BtcLean.Impl.ISA.RV64.Parse (Room OpenVector Made Far inputLayout outputLayout vectorLayout
  scriptRoom cost segwit_inputs segwit_outputs)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

/-- The function has read the inputs and the outputs behind the flags. -/
def TxPair (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (q : Word) (ver : UInt32) (most : Nat)
    (flags : UInt8) (bs : List UInt8) (t : State) : Prop :=
  (∃ (ins : CountedList TxIn) (outs : CountedList TxOut) (r1 rest : List UInt8) (c : Nat)
      (d : Word), Codec.decode bs = some (ins, r1) ∧ Codec.decode r1 = some (outs, rest) ∧
    rest.length ≤ bs.length ∧ c + 3 * rest.length ≤ most ∧
    t.pc = coreAMD64ReadTxBase + 1051#64 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 - 312#64 ∧
    Forward t.regs ∧ TxMid p lib H fs kind v l r m a b size q ver c rest t.mem ∧
    OpenVector H inputLayout m (r 4 - 120#64) d ins.val t.mem ∧
    Made H (vectorLayout outputLayout) (Far H m d (104 * ins.val.length)) (r 4 - 96#64) outs.val
      t.mem ∧ readLE t.mem (r 4 - 201#64) 1 = flags.toBitVec.setWidth 64) ∨
  (decodeSegwit ver bs = none ∧ Thrown t)

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b q : Word}
  {size c most all : Nat} {ver : UInt32} {flags : UInt8} {rest : List UInt8} {m heap : Memory}
  {r u : Nat → Word} {g : Flags}

set_option maxRecDepth 65536 in
/-- The inputs and the outputs. -/
theorem txSegwit (site : TxSite p r l a b size)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m)
    (whole : Room H m all) (enough : most + 100 + scriptRoom ≤ all)
    (s : TxFlagged p lib H fs kind v l r m a b size q ver c flags rest u heap)
    (paid : c + 3 * rest.length ≤ most) :
    Leads p lib ⟨coreAMD64ReadTxBase + 996#64, u, g, heap, fs⟩
      (TxPair p lib H fs kind v l r m a b size q ver most flags rest) := by
  have ⟨mid, flag, ⟨i1, i2, i3⟩, ⟨z1, z2, z3⟩, u4, df⟩ := s
  have ⟨env, frame, feed, pair, since, argument, outPlace, inPlace, here, there, version⟩ := mid
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have stack := site.stack
  have code' := code .readTx
  x_run code'
  refine leads_pause (known := fun out =>
    Changes [(r 4 - 256#64, 8), (r 4 - 248#64, 8), (r 4 - 320#64, 8)] heap out ∧
    readLE out (r 4 - 256#64) 8 = r 4 - 96#64 ∧ readLE out (r 4 - 248#64) 8 = r 4 - 120#64 ∧
    readLE out (r 4 - 320#64) 8 = 2143923#64 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, env⟩
    fun m1 ⟨stores, outPlace1, inPlace1, back, env1⟩ => ?_
  have mid1 := mid.called site owns stores outPlace1 inPlace1 env1
  have low := since.owned owns.stack
  have headers := (Since.changes (H := H) stores (by
    simpa using ⟨taken_part low (b := r 4 - 256#64) (k := 8) (by region),
      taken_part low (b := r 4 - 248#64) (k := 8) (by region),
      taken_part low (b := r 4 - 320#64) (k := 8) (by region)⟩)).copy
    (taken_part low (b := r 4 - 224#64) (k := 144) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have j1 : readLE m1 (r 4 - 120#64) 8 = 0#64 := by x_fact
  have j2 : readLE m1 (r 4 - 112#64) 8 = 0#64 := by x_fact
  have j3 : readLE m1 (r 4 - 104#64) 8 = 0#64 := by x_fact
  have flag1 : readLE m1 (r 4 - 201#64) 1 = flags.toBitVec.setWidth 64 := by x_fact
  refine (txInputs (g := g) site owns mid1 j1 j2 j3 (by
      change Canonical (readLE m1 (r 4 + -320#64) 8)
      rw [show r 4 + -320#64 = r 4 - 320#64 by bv_omega, back]
      unfold Canonical
      decide)
    (by x_fact) (by x_fact) (by x_fact) (by x_fact)
    (whole.after mid1.since (by omega))).bind fun t done => ?_
  rcases done with ⟨ins, r1, d, next, took, at_, tls, t4, t3, forward, mid2, opened, same1,
    same2⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨segwit_inputs none, thrown⟩)
  obtain ⟨pc, w, g2, m2, fs2⟩ := t
  dsimp only at at_ tls t4 t3 forward mid2 opened same1 same2
  subst tls
  have at2 : pc = 2143923#64 := at_.trans (by x_fact)
  subst at2
  have cost1 : c + cost 3 rest r1 + 3 * r1.length ≤ most := by
    unfold cost
    omega
  have flag2 : readLE m2 (r 4 - 201#64) 1 = flags.toBitVec.setWidth 64 := by x_fact
  have k1 : readLE m2 (r 4 - 96#64) 8 = 0#64 := by x_fact
  have k2 : readLE m2 (r 4 - 88#64) 8 = 0#64 := by x_fact
  have k3 : readLE m2 (r 4 - 80#64) 8 = 0#64 := by x_fact
  change w 3 = _ at t3
  have env2 := mid2.env
  have inPlace2 := mid2.inPlace
  have code' := env2.code .readTx
  x_run code'
  refine leads_pause (known := fun out =>
    Changes [(r 4 - 256#64, 8), (r 4 - 248#64, 8), (r 4 - 320#64, 8)] m2 out ∧
    readLE out (r 4 - 256#64) 8 = r 4 - 96#64 ∧ readLE out (r 4 - 248#64) 8 = r 4 - 120#64 ∧
    readLE out (r 4 - 320#64) 8 = 2143947#64 ∧ ParseHost p lib H fs2 kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, env2⟩
    fun m3 ⟨stores2, outPlace3, inPlace3, back3, env3⟩ => ?_
  have mid3 := mid2.called site owns stores2 outPlace3 inPlace3 env3
  have low2 := mid2.since.owned owns.stack
  have step2 := Since.changes (H := H) stores2 (by
    simpa using ⟨taken_part low2 (b := r 4 - 256#64) (k := 8) (by region),
      taken_part low2 (b := r 4 - 248#64) (k := 8) (by region),
      taken_part low2 (b := r 4 - 320#64) (k := 8) (by region)⟩)
  have opened3 := opened.since step2
    (step2.copy (taken_part low2 (b := r 4 - 120#64) (k := 24) (by region))
      (by simpa using ⟨by region, by region, by region⟩))
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun y hit => (taken_part owns.stack (b := r 4 - 256#64) (k := 8) (by region)).hit
          (r := (r 4 - 256#64, 8)) hit,
        fun y hit => (taken_part owns.stack (b := r 4 - 248#64) (k := 8) (by region)).hit
          (r := (r 4 - 248#64, 8)) hit,
        fun y hit => (taken_part owns.stack (b := r 4 - 320#64) (k := 8) (by region)).hit
          (r := (r 4 - 320#64, 8)) hit⟩)
  have flag3 : readLE m3 (r 4 - 201#64) 1 = flags.toBitVec.setWidth 64 := by x_fact
  have l1 : readLE m3 (r 4 - 96#64) 8 = 0#64 := by x_fact
  have l2 : readLE m3 (r 4 - 88#64) 8 = 0#64 := by x_fact
  have l3 : readLE m3 (r 4 - 80#64) 8 = 0#64 := by x_fact
  refine (txOutputs (g := g2) site owns mid3 opened3 l1 l2 l3 (by
      change Canonical (readLE m3 (r 4 + -320#64) 8)
      rw [show r 4 + -320#64 = r 4 - 320#64 by bv_omega, back3]
      unfold Canonical
      decide) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
    (whole.after mid3.since (by unfold cost at cost1 ⊢; omega))).bind fun t done => .done ?_
  rcases done with ⟨outs, r2, next2, took2, at_, tls, t4, t3, forward2, mid4, opened4, made,
    same⟩ | ⟨none, thrown⟩
  swap
  · exact .inr ⟨segwit_outputs next none, thrown⟩
  obtain ⟨pc, w2, g3, m4, fs4⟩ := t
  dsimp only at at_ tls t4 t3 forward2 mid4 opened4 made same
  have at3 : pc = 2143947#64 := at_.trans (by x_fact)
  subst at3 tls
  refine .inl ⟨ins, outs, r1, r2, _, d, next, next2, by omega, ?_, rfl, rfl, t4, forward2, mid4,
    opened4, made, by x_fact⟩
  unfold cost at cost1 ⊢
  omega

end BtcLean.Impl.ISA.X86.Parse
