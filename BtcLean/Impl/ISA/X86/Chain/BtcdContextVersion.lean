import BtcLean.Consensus.Header.Version
import BtcLean.Impl.ISA.RV64.Chain.BtcdContextVersion
import BtcLean.Impl.ISA.X86.Chain.BtcdNode
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ParamsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.VersionsAt

/-!
  # The version rule of CheckBlockHeaderContext in btcd on x86-64

  From three heights on, a block needs at least the version 2, 3 or 4. The
  version is a signed number.

  Checked claims:
  * `leads_versionRule`: the code goes to the error exactly if the version is
    too old.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Given Now ParamsAt VersionsAt count_le count_lt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {q : Nat → Word} {heap : Memory} {ctx : HeaderContext}
  {f g : Flags} {fs : Word}
  {p : PowParams}

/-- The version as a signed number. -/
private theorem version_word (h : BlockHeader) :
    BitVec.setWidth 32 (BitVec.ofNat 64 h.version.toNat) = h.version.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have := h.version.toNat_lt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
  omega

set_option maxRecDepth 65536 in
/-- The code of the version rule goes to one of two addresses. -/
theorem leads_versionRule {post : State → Prop} {a : Word} {v : HeaderVersionParams}
    {depth k : Nat} {A : Activation} {sp : Word} {w l n : List (Word × Nat)}
    (code : Linked G.p BtcdHeaderAMD64.image heap) (head : HeaderAt G S a ctx.header)
    (table : ParamsAt G.base S (q 0) p) (versions : VersionsAt S (q 0) v)
    (now : Now G.base S A sp depth w l n k heap) (spill : Shown (reads G.p) 8 (q 4 + 320#64, 8))
    (slot : readLE heap (q 4 + 320#64) 8 = a)
    (level : q 1 = BitVec.ofNat 64 ctx.height) (low : ctx.height < 2 ^ 31)
    (pass : ∀ (u : Nat → Word) (g : Flags), u 4 = q 4 → u 14 = q 14 → ¬OldVersion v ctx →
      Leads G.p G.lib ⟨0x7c3a68#64, u, g, heap, fs⟩ post)
    (fail : ∀ (u : Nat → Word) (g : Flags), u 4 = q 4 → u 14 = q 14 → u 2 = a → OldVersion v ctx →
      Leads G.p G.lib ⟨0x7c39dc#64, u, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c39ab#64, q, g, heap, fs⟩ post := by
  have shown₁ : Shown (reads G.p) _ _ := head.shown
  have own₁ := head.own
  have version := head.version
  have shown₂ : Shown (reads G.p) _ _ := table.shown
  have own₂ := table.own
  obtain ⟨two, three, four, small₂, small₃, small₄⟩ := versions
  have still := now.world.still
  generalize at_ : q 0 = b at *
  have signed := version_word ctx.header
  have value : ctx.header.version.toBitVec.toInt = ctx.header.signedVersion := rfl
  generalize ctx.header.version.toBitVec = V at signed value
  have third : ∀ (u : Nat → Word) (g : Flags), u 4 = q 4 → u 14 = q 14 → u 2 = a → u 0 = b →
      u 6 = BitVec.setWidth 64 V → u 1 = BitVec.ofNat 64 ctx.height →
      ¬(ctx.header.signedVersion < 2 ∧ v.bip34Height ≤ ctx.height) →
      ¬(ctx.header.signedVersion < 3 ∧ v.bip66Height ≤ ctx.height) →
      Leads G.p G.lib ⟨0x7c39ca#64, u, g, heap, fs⟩ post := by
    intro u g top thread one table number level first second
    xgo_run
    refine leads_branch (fun new => ?_) fun old => ?_
    · refine pass _ _ top thread ?_
      rintro (bad | bad | bad)
      · exact first bad
      · exact second bad
      · exact absurd (value ▸ new : 4 ≤ ctx.header.signedVersion) (not_le.mpr bad.1)
    · xgo_run
      simp only [narrow_ofNat, toInt_small32 small₄, toInt_small32 low]
      refine leads_branch (fun early => ?_) fun late => ?_
      · refine pass _ _ top thread ?_
        rintro (bad | bad | bad)
        · exact first bad
        · exact second bad
        · exact absurd (Int.ofNat_lt.mp early) (not_lt.mpr bad.2)
      · exact fail _ _ top thread one (.inr (.inr
          ⟨not_le.mp (value ▸ old), not_lt.mp fun less => late (Int.ofNat_lt.mpr less)⟩))
  have second : ∀ (u : Nat → Word) (g : Flags), u 4 = q 4 → u 14 = q 14 → u 2 = a → u 0 = b →
      u 6 = BitVec.setWidth 64 V → u 1 = BitVec.ofNat 64 ctx.height →
      ¬(ctx.header.signedVersion < 2 ∧ v.bip34Height ≤ ctx.height) →
      Leads G.p G.lib ⟨0x7c39c0#64, u, g, heap, fs⟩ post := by
    intro u g top thread one table number level first
    xgo_run
    refine leads_branch (fun new => ?_) fun old => ?_
    · refine third _ _ ?_ ?_ ?_ ?_ ?_ ?_ first fun bad =>
        absurd (value ▸ new : 3 ≤ ctx.header.signedVersion) (not_le.mpr bad.1)
      all_goals simp only [*]
    · xgo_run
      simp only [narrow_ofNat, toInt_small32 small₃, toInt_small32 low]
      refine leads_branch (fun late => ?_) fun early => ?_
      · exact fail _ _ top thread one (.inr (.inl ⟨not_le.mp (value ▸ old), Int.ofNat_le.mp late⟩))
      · refine third _ _ ?_ ?_ ?_ ?_ ?_ ?_ first fun bad =>
          early (Int.ofNat_le.mpr bad.2)
        all_goals simp only [*]
  xgo_run
  rw [signed]
  refine leads_branch (fun new => ?_) fun old => ?_
  · refine second _ _ ?_ ?_ ?_ ?_ ?_ ?_ fun bad =>
      absurd (value ▸ new : 2 ≤ ctx.header.signedVersion) (not_le.mpr bad.1)
    all_goals simp only [readPut, *]
  · xgo_run
    simp only [narrow_ofNat, toInt_small32 small₂, toInt_small32 low]
    refine leads_branch (fun late => ?_) fun early => ?_
    · exact fail _ _ (by simp only [readPut, *]) (by simp only [readPut, *])
        (by simp only [readPut, *]) (.inl ⟨not_le.mp (value ▸ old), Int.ofNat_le.mp late⟩)
    · xgo_run 544
      refine second _ _ ?_ ?_ ?_ ?_ ?_ ?_ fun bad =>
        early (Int.ofNat_le.mpr bad.2)
      all_goals simp only [readPut, *]

end BtcLean.Impl.ISA.X86.Chain
