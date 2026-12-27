import BtcLean.Impl.ISA.X86.LoopRedeemJob
import BtcLean.Impl.ISA.X86.LoopRedeems
import BtcLean.Impl.ISA.X86.LoopStepsNeed

/-!
  # The library serves the scripts of a P2SH input on x86-64

  Checked claims:
  * With the prices of all scripts and the contracts of the library, the loop has everything
    it needs for the input script, the output script and the redeem script.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {flags : Script.Flags}
  {ctx : SpendContext} {pl : Place} {S : Scripts} {base F need c : Nat}
  {extra : (Word → Prop) → Memory → Prop}
  {steady : ∀ I J m heap, extra I m → (∀ x, I x → J x ∧ heap x = m x) → extra J heap}
  {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}

/-- The loop has everything it needs for the P2SH spend `ctx`, with the signature cache `sc` that
`C` allows, if CheckSignature meets its contract for the caches that `C` allows. The job may know
more about the memory. -/
theorem redeem_needsBy (sub : ∀ I m, extra I m → RedeemInputs p ctx pl S I m sc C)
    (r : Runtime p lib H f)
    (grows : PayToHash.Grows p lib H f.stack) (user : Canonical p) (two : pl.count = 2)
    (tap : pl.tap = 0) (rows : pl.rows = 1003) (lined : pl.table.toNat % 8 = 0)
    (P : ∀ (pl' : Place) script, pl'.vm = pl.vm → script.length ≤ 10000 →
      Prices (Job.next { redeemJob p H flags ctx pl S base need with
          extra := extra, steady := steady }
        ⟨flags, .base, ctx.signatureChecker none none, script⟩ pl') f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (parsed : ∀ i < 2, Spend.Parses (S i).1) (size : (S 0).1.length ≤ 10000)
    (lock : isPayToScriptHash (S 1).1 = true)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    RedeemNeeds { redeemJob p H flags ctx pl S F (need + 248) with
      extra := extra, steady := steady } lib f.stack f.stack f.stack f.hash c S := by
  have deep : 2200 + f.stack ≤ need := (P pl [] rfl (by simp)).deep
  have le : base ≤ F := (Nat.le_add_right _ _).trans (more 0 (by decide))
  have steps (pl' : Place) (script : List UInt8) (vm : pl'.vm = pl.vm)
      (short : script.length ≤ 10000)
      (list : pl'.count < 2 ^ 63 ∧ (pl'.table + word (24 * pl'.index)).toNat % 8 = 0) :
      StepNeeds (Job.next { redeemJob p H flags ctx pl S F (need + 248) with
          extra := extra, steady := steady }
        ⟨flags, .base, ctx.signatureChecker none none, script⟩ pl') lib f.stack :=
    steps_needBy (j := Job.next { redeemJob p H flags ctx pl S base need with
          extra := extra, steady := steady }
        ⟨flags, .base, ctx.signatureChecker none none, script⟩ pl')
      (fun _ _ h => (sub _ _ h).inputs.image) (fun _ _ h => vm ▸ (sub _ _ h).inputs.spend) r user
      (P pl' script vm short) nofun nofun
      rfl list more (fun _ _ h => (sub _ _ h).inputs.allowed)
      fun K heap h => checks K heap (sub _ _ h).inputs.allowed
  have even (table : Word) (k : Nat) (h : table.toNat % 8 = 0) :
      (table + word (24 * k)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  exact {
    turn := {
      code := fun _ _ h => (sub _ _ h).inputs.image.step
      loop := fun _ _ h => (sub _ _ h).inputs.image.text (by simp [loopTexts])
      clear := fun _ _ h => (sub _ _ h).inputs.image.clear r
      error := fun _ _ h => (sub _ _ h).inputs.image.error r
      deep := by change 208 + f.stack ≤ need + 248 ∧ 272 ≤ need + 248; omega
      few := by change pl.count < 2 ^ 61; omega
      version := fun _ _ h => (sub _ _ h).inputs.spend.version
      entry := fun _ _ h => (sub _ _ h).inputs.entry
      parsed := by change ∀ i < pl.count, _; rw [two]; exact parsed
      base := ⟨rfl, tap⟩
      rows := rows }
    hash := {
      image := fun _ _ h => (sub _ _ h).image
      calls := {
        makes := (r.signing (fun _ => False) fun _ => 0).makes
        slices := (r.signing (fun _ => False) fun _ => 0).slices
        compares := (r.signing (fun _ => False) fun _ => 0).compares
        boxes := (r.signing (fun _ => False) fun _ => 0).boxes
        concats := r.joins
        grows := grows
        hashes := r.hash160 }
      deep := by change 272 + f.stack ≤ need + 248 ∧ 312 ≤ need + 248; omega }
    check := fun _ _ h => (sub _ _ h).inputs.image.final r
    steps := fun i lt => steps _ _ rfl (by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact size
      · obtain ⟨tail, eq, length⟩ := scriptHash_head lock
        change (S 1).1.length ≤ 10000
        rw [eq, List.length_cons, List.length_cons, length]
        decide) ⟨by change pl.count < 2 ^ 63; omega, even _ _ lined⟩
    redeem := fun table text cap script lined short _ =>
      steps _ _ rfl (short.trans (by decide)) ⟨by change 3 < 2 ^ 63; decide, even _ _ lined⟩
    mark := fun _ _ h => (sub _ _ h).inputs.spend.mark
    two := two
    lock := lock
    deep := by change 352 + f.stack ≤ need + 248; omega
    pay := fun n le' => by
      have : 4 * H.charge 24 + H.charge 1 + H.charge n ≤ base :=
        (P pl [] rfl (by simp)).small n le'
      change H.charge n + H.charge 24 ≤ F
      omega
    copy := copy }

/-- The loop has everything it needs for the P2SH spend `ctx`. The job may know more about the
memory. -/
theorem redeem_needs (sub : ∀ I m, extra I m → RedeemInputs p ctx pl S I m) (r : Runtime p lib H f)
    (grows : PayToHash.Grows p lib H f.stack) (user : Canonical p) (two : pl.count = 2)
    (tap : pl.tap = 0) (rows : pl.rows = 1003) (lined : pl.table.toNat % 8 = 0)
    (P : ∀ (pl' : Place) script, pl'.vm = pl.vm → script.length ≤ 10000 →
      Prices (Job.next { redeemJob p H flags ctx pl S base need with
          extra := extra, steady := steady }
        ⟨flags, .base, ctx.signatureChecker none none, script⟩ pl') f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (parsed : ∀ i < 2, Spend.Parses (S i).1) (size : (S 0).1.length ≤ 10000)
    (lock : isPayToScriptHash (S 1).1 = true) :
    RedeemNeeds { redeemJob p H flags ctx pl S F (need + 248) with
      extra := extra, steady := steady } lib f.stack f.stack f.stack f.hash c S :=
  redeem_needsBy sub r grows user two tap rows lined P more copy parsed size lock
    fun K heap _ => (r.signing K heap).checks

end BtcLean.Impl.ISA.X86.Loop
