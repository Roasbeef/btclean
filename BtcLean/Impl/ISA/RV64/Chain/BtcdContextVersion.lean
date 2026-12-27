import BtcLean.Consensus.Header.Version
import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.ContextParts
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ParamsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.VersionsAt

/-!
  # The version rule of CheckBlockHeaderContext in btcd on RV64

  From three heights on, a block needs at least the version 2, 3 or 4. The
  version is a signed number.

  Checked claims:
  * `leads_versionRule`: the code goes to the error exactly if the version is
    too old.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {q : Nat → Word} {heap : Memory} {ctx : HeaderContext}
  {p : PowParams}

/-- The version as a signed number. -/
private theorem version_signed (h : BlockHeader) :
    (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 h.version.toNat))).toInt =
      h.signedVersion := by
  have same : BitVec.setWidth 32 (BitVec.ofNat 64 h.version.toNat) = h.version.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have := h.version.toNat_lt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
    omega
  rw [same, BitVec.toInt_signExtend_of_le (by decide)]
  rfl

/-- The version is too old for the height. -/
def OldVersion (v : HeaderVersionParams) (ctx : HeaderContext) : Prop :=
  ctx.header.signedVersion < 2 ∧ v.bip34Height ≤ ctx.height ∨
    ctx.header.signedVersion < 3 ∧ v.bip66Height ≤ ctx.height ∨
      ctx.header.signedVersion < 4 ∧ v.bip65Height ≤ ctx.height

set_option maxRecDepth 65536 in
/-- The code of the version rule goes to one of two addresses. -/
theorem leads_versionRule {post : State → Prop} {a : Word} {v : HeaderVersionParams}
    {depth k : Nat} {A : Activation} {sp : Word} {w l n : List (Word × Nat)}
    (parts : Linked G.p ContextPart.image heap) (head : HeaderAt G S a ctx.header)
    (table : ParamsAt G S (q 10) p) (versions : VersionsAt S (q 10) v)
    (now : Now G S A sp depth w l n k heap) (spill : Shown G.p.readable 8 (q 2 + 320#64, 8))
    (slot : readLE heap (q 2 + 320#64) 8 = a)
    (level : q 5 = BitVec.ofNat 64 ctx.height) (low : ctx.height < 2 ^ 31)
    (pass : ∀ u : Nat → Word, u 2 = q 2 → u 27 = q 27 → ¬OldVersion v ctx →
      Leads G.p G.lib ⟨0x2f5570#64, u, heap⟩ post)
    (fail : ∀ u : Nat → Word, u 2 = q 2 → u 27 = q 27 → u 6 = a → OldVersion v ctx →
      Leads G.p G.lib ⟨0x2f5518#64, u, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f54e0#64, q, heap⟩ post := by
  have shown₁ := head.shown
  have own₁ := head.own
  have version := head.version
  have shown₂ := table.shown
  have own₂ := table.own
  obtain ⟨two, three, four, small₂, small₃, small₄⟩ := versions
  have still := now.world.still
  generalize at_ : q 10 = b at *
  generalize signed : BitVec.signExtend 64 (BitVec.setWidth 32
    (BitVec.ofNat 64 ctx.header.version.toNat)) = V at *
  have value : V.toInt = ctx.header.signedVersion := signed ▸ version_signed ctx.header
  have third : ∀ u : Nat → Word, u 2 = q 2 → u 27 = q 27 → u 6 = a → u 10 = b → u 7 = V →
      u 5 = BitVec.ofNat 64 ctx.height →
      ¬(ctx.header.signedVersion < 2 ∧ v.bip34Height ≤ ctx.height) →
      ¬(ctx.header.signedVersion < 3 ∧ v.bip66Height ≤ ctx.height) →
      Leads G.p G.lib ⟨0x2f5506#64, u, heap⟩ post := by
    intro u top thread one table number level first second
    go_run
    refine leads_branch (fun new => ?_) fun old => ?_
    · refine pass _ (by simp only [readPut]) (by simp only [readPut]) ?_
      rintro (bad | bad | bad)
      · exact first bad
      · exact second bad
      · exact absurd (value ▸ new : 4 ≤ ctx.header.signedVersion) (not_le.mpr bad.1)
    · go_run
      rw [height_signed small₄, height_signed low]
      refine leads_branch (fun early => ?_) fun late => ?_
      · refine pass _ (by simp only [readPut]) (by simp only [readPut]) ?_
        rintro (bad | bad | bad)
        · exact first bad
        · exact second bad
        · exact absurd ((count_lt (by omega) (by omega)).mp early) (not_lt.mpr bad.2)
      · exact fail _ (by simp only [readPut]) (by simp only [readPut])
          (by simp only [readPut]) (.inr (.inr ⟨not_le.mp (value ▸ old), not_lt.mp fun less =>
            late ((count_lt (by omega) (by omega)).mpr less)⟩))
  have second : ∀ u : Nat → Word, u 2 = q 2 → u 27 = q 27 → u 6 = a → u 10 = b → u 7 = V →
      u 5 = BitVec.ofNat 64 ctx.height →
      ¬(ctx.header.signedVersion < 2 ∧ v.bip34Height ≤ ctx.height) →
      Leads G.p G.lib ⟨0x2f54f6#64, u, heap⟩ post := by
    intro u top thread one table number level first
    go_run
    refine leads_branch (fun new => ?_) fun old => ?_
    · refine third _ ?_ ?_ ?_ ?_ ?_ ?_ first fun bad =>
        absurd (value ▸ new : 3 ≤ ctx.header.signedVersion) (not_le.mpr bad.1)
      all_goals simp only [readPut, *]
    · go_run
      rw [height_signed small₃, height_signed low]
      refine leads_branch (fun late => ?_) fun early => ?_
      · exact fail _ (by simp only [readPut]) (by simp only [readPut])
          (by simp only [readPut]) (.inr (.inl ⟨not_le.mp (value ▸ old),
            (count_le (by omega) (by omega)).mp late⟩))
      · refine third _ ?_ ?_ ?_ ?_ ?_ ?_ first fun bad =>
          early ((count_le (by omega) (by omega)).mpr bad.2)
        all_goals simp only [readPut, *]
  go_run
  rw [signed]
  refine leads_branch (fun new => ?_) fun old => ?_
  · refine second _ ?_ ?_ ?_ ?_ ?_ ?_ fun bad =>
      absurd (value ▸ new : 2 ≤ ctx.header.signedVersion) (not_le.mpr bad.1)
    all_goals simp only [readPut, *]
  · go_run
    rw [height_signed small₂, height_signed low]
    refine leads_branch (fun late => ?_) fun early => ?_
    · exact fail _ (by simp only [readPut]) (by simp only [readPut])
        (by simp only [readPut]) (.inl ⟨not_le.mp (value ▸ old),
          (count_le (by omega) (by omega)).mp late⟩)
    · refine second _ ?_ ?_ ?_ ?_ ?_ ?_ fun bad =>
        early ((count_le (by omega) (by omega)).mpr bad.2)
      all_goals simp only [readPut, *]

end BtcLean.Impl.ISA.RV64.Chain
