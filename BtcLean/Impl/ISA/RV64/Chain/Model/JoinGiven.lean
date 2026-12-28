import BtcLean.Impl.ISA.RV64.Chain.BestGiven
import BtcLean.Impl.ISA.RV64.Chain.ContextGiven
import BtcLean.Impl.ISA.RV64.Chain.Model.ExtendBox
import BtcLean.Impl.ISA.RV64.Chain.Model.JoinState
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsDifficulty
import BtcLean.Impl.ISA.RV64.Chain.NewBlock

/-!
  # The constants and the new block for a call of maybeAcceptBlock

  Checked claims:
  * `join_given`: the program has the constants, and the BlockChain has the database, the index
    and the view.
  * `join_context`: the network has the genesis block and no checkpoints.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go Wide

variable {serve : Word → State → State} {D : Ledger} {V : IndexView} {S : Given} {m : Memory}
  {bytes : Array (BitVec 8)} {e msg txs n s c : Nat} {new : Hash256}

/-- The constants and the objects of the BlockChain. -/
theorem join_given (update : serve 0x34bfc0#64 = nothing) (info : serve 0x2bda40#64 = silent)
    (small : bytes.size ≤ 0x100000) (more : Extend (given (parts bytes)) (S.keep m joinInputs))
    (page : Holds ⟨fun _ => True, m⟩ 0x0f800000
      (joinPage e D.pow D.params.genesis.header msg txs n new s c)) (low : e < 2 ^ 63)
    (usable : Usable D.pow) (one' : s < 2 ^ 32) (two' : c < 2 ^ 32) :
    BestGiven (program serve) V (S.keep m joinInputs) 0x0f800000#64 0x0f800200#64 0x0f800240#64
      0x34beb0#64 0x34bfc0#64 := by
  obtain ⟨-, db, -, -, -, ⟨index, view⟩, -⟩ := page.joinChain low usable.small one' two'
  obtain ⟨table, -⟩ := page.joinIndex
  have here {k n al : Nat} (step : k % al = 0) (fit : 8 % al = 0) (le : k + n ≤ 0x1000) :
      Owned access.readable access.writable al (BitVec.ofNat 64 (0x0f800000 + k), n) :=
    far_owned step fit le
  have entry := Constant.extend (updateMethod_loaded small) more
  have entry' := Constant.extend (viewMethod_loaded small) more
  have first : Within (S.keep m joinInputs).I (0x0f800000#64, 124) :=
    keep_within (by simp [joinInputs])
  have second : Within (S.keep m joinInputs).I (0x0f800094#64, 92) :=
    keep_within (by simp [joinInputs])
  have at_ : readLE (S.keep m joinInputs).start (0x0f800000#64 + 32#64) 8 = databaseTable := db
  have place : Shown (program serve).p.readable 8 (0x0f800000#64 + 32#64, 16) :=
    (here (k := 32) (n := 16) (by decide) (by decide) (by decide)).toShown
  exact {
    types := BtcdTypes.extend (types_loaded small) more
    switches := SwitchTypes.extend (switchTypes_loaded small) more
    logs := LogTypes.extend (logTypes_loaded small) more
    list := Constant.extend (listType_constant small) more
    element := Constant.extend (elementType_constant small) more
    closure := Constant.extend (flushClosureType_loaded small) more
    output := Constant.extend (spentOutputType_loaded small) more
    logger := ⟨_, _, _, more.extends.logger (infoLogger info small)⟩
    database := ⟨_, database update entry (by decide) (by decide)
      ((keep_within (r := (0x0f800200#64, 24)) (by simp [joinInputs])).part (by region)) table⟩
    site := ⟨(here (k := 160) (n := 16) (by decide) (by decide) (by decide)).toShown,
      second.part (by region), index, view,
      here (k := 0x200) (n := 64) (by decide) (by decide) (by decide),
      here (k := 0x240) (n := 32) (by decide) (by decide) (by decide)⟩
    store := {
      shown := place
      own := first.part (by region)
      shown' := by rw [at_]; exact ⟨by decide, by decide, fun _ _ => trivial⟩
      own' := by rw [at_]; exact entry'.own
      method := by
        rw [at_]
        exact Pinned.read_words (l := [0x34beb0#64]) entry'.mapped (i := 0) (by decide)
      even := by decide }
    save := {
      shown := place
      own := first.part (by region)
      shown' := by rw [at_]; exact ⟨by decide, by decide, fun _ _ => trivial⟩
      own' := by rw [at_]; exact entry.own
      method := by
        rw [at_]
        exact Pinned.read_words (l := [0x34bfc0#64]) entry.mapped (i := 0) (by decide)
      even := by decide }
    first := (here (k := 0) (n := 1) (by decide) (by decide) (by decide)).toShown
    cache := (here (k := 184) (n := 8) (by decide) (by decide) (by decide)).toShown
    cacheOwn := second.part (by region) }

/-- The network and the chain with the genesis block. -/
theorem join_context (state : serve deploymentBase = deployed)
    (libs : BlockContextLibs (program serve) S) {t o f : Word}
    (logger : Logger (program serve) S 0xa87720#64 t o f) (null : ¬S.I 0#64)
    (ext : Extends S (S.keep m joinInputs))
    (page : Holds ⟨fun _ => True, m⟩ 0x0f800000
      (joinPage e D.pow D.params.genesis.header msg txs n new s c)) (low : e < 2 ^ 63)
    (even : e % 8 = 0)
    (usable : Usable D.pow)
    (params : Holds S e (paramsBytes e D.pow (headerParams D.pow D.params).version))
    (heights : (headerParams D.pow D.params).version.bip34Height < 2 ^ 31 ∧
      (headerParams D.pow D.params).version.bip66Height < 2 ^ 31 ∧
      (headerParams D.pow D.params).version.bip65Height < 2 ^ 31)
    (some : 0 < D.pow.powLimit) (bounds : D.pow.RetargetArithmeticBounded)
    (valid : (D.pow.deriveTarget D.params.genesis.header.bits).isSome)
    (fixed : D.pow.noRetargeting = true → D.params.genesis.header.bits = D.pow.powLimitCompact)
    (one : D.params.scriptFlags.checkSequenceVerifyHeight ≤ 1)
    (two : D.params.scriptFlags.segwitHeight ≤ 1)
    (one' : s < 2 ^ 32) (two' : c < 2 ^ 32) :
    ContextGiven (program serve) (ledger D) (S.keep m joinInputs) 0x0f800000#64 0x0f800100#64
      [D.params.genesis.header] 0#64 0#64 (fun _ _ => true) (· = .none) := by
  obtain ⟨none, -, link, ⟨least, most, interval⟩, -⟩ := page.joinChain low usable.small one' two'
  have more : Extend S (S.keep m joinInputs) := fun x own => ⟨ext.sub x own, ext.same x own⟩
  have here {k n al : Nat} (step : k % al = 0) (fit : 8 % al = 0) (le : k + n ≤ 0x1000) :
      Owned access.readable access.writable al (BitVec.ofNat 64 (0x0f800000 + k), n) :=
    far_owned step fit le
  have first : Within (S.keep m joinInputs).I (0x0f800000#64, 124) :=
    keep_within (by simp [joinInputs])
  have at_ : readLE (S.keep m joinInputs).start (0x0f800000#64 + 48#64) 8 =
      BitVec.ofNat 64 e := link
  have net := params.params (serve := serve) even usable.limit usable.small usable.long
    usable.some
  exact {
    libs := BlockContextLibs.extend libs more
    logger := ⟨_, _, _, more.logger logger⟩
    delay := deployment state one
    witness := deployment state two
    null := fun own => own.elim null fun ⟨s, mem, hit⟩ => by
      simp only [joinInputs, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd (show BitVec.toNat _ < _ from hit) (by decide)
    net := {
      shown := (here (k := 0) (n := 128) (by decide) (by decide) (by decide)).toShown
      field := first.part (by region)
      own := first.part (by region)
      params := by rw [at_]; exact ext.params net
      least := least
      most := most
      interval := interval
      some := usable.some
      few := by
        have : D.pow.interval ≤ D.pow.targetTimespan := Nat.div_le_self ..
        have := usable.small
        change D.pow.interval < _
        omega }
    versions := by
      rw [show (ledger D).pow = D.pow from rfl, at_]
      exact ext.versions net (params.versions heights)
    checks := checkpoints_none
      (here (k := 8) (n := 8) (by decide) (by decide) (by decide)).toShown
      (first.part (by region)) none
      (here (k := 240) (n := 16) (by decide) (by decide) (by decide))
    some := some
    bounds := bounds
    valid := fun h mem => List.mem_singleton.mp mem ▸ valid
    fixed := fun same h mem => List.mem_singleton.mp mem ▸ fixed same }

end BtcLean.Impl.ISA.RV64.Chain.Model
