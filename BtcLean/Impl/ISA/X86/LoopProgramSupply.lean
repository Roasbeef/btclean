import BtcLean.Impl.ISA.X86.LoopPressing
import BtcLean.Impl.ISA.X86.LoopProgramCalls
import BtcLean.Impl.ISA.X86.LoopProgramJob
import BtcLean.Impl.ISA.X86.LoopProgramNeeds
import BtcLean.Impl.ISA.X86.LoopStepsNeed
import BtcLean.Impl.ISA.X86.LoopTurnNeeds

/-!
  # The library serves the scripts of a witness program on x86-64

  Checked claims:
  * With the prices of all scripts and the contracts of the library, the loop has everything
    it needs for the legacy scripts and for the witness script. This holds with any signature
    cache for which CheckSignature meets its contract.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.WitnessTurn (Precedes)
open BtcLean.Script

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {flags : Script.Flags}
  {ctx : SpendContext} {pl pl' : Place} {S : Scripts} {base F need c : Nat} {mark : Word}
  {hashed : Prop} {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}

/-- The prices of all scripts of the spend `ctx`. The mark is 1 for a program inside P2SH. -/
def ProgramPrices (p : Permissions) (H : GoHeap) (flags : Script.Flags) (ctx : SpendContext)
    (pl : Place) (S : Scripts) (base need : Nat) (f : Fees) (mark : Word := 0)
    (hashed : Prop := True) (sc : Word := 0)
    (C : (Word → Prop) → Memory → Word → Prop := fun _ _ sc => sc = 0) : Prop :=
  ∀ (version : SigVersion) (pl' : Place) script, version ≠ .tapscript → pl'.vm = pl.vm →
    script.length ≤ 10000 → Prices ((programJob p H flags ctx pl S base need mark hashed sc C).next
      ⟨flags, version, ctx.signatureChecker none none, script⟩ pl') f

/-- Step does what the Script rule says in every script of the spend. -/
theorem program_stepsBy {version : SigVersion} {script : List UInt8}
    (r : Runtime p lib H f) (wires : WireCalls p lib H f.stack f.wire)
    (sums : ShaCalls p lib H f.stack f.wire) (user : Canonical p)
    (P : ProgramPrices p H flags ctx pl S base need f mark hashed sc C)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F) (ecdsa : version ≠ .tapscript)
    (cached : version = .witnessV0 → hashed)
    (vm : pl'.vm = pl.vm) (short : script.length ≤ 10000)
    (list : pl'.count < 2 ^ 63 ∧ (pl'.table + word (24 * pl'.index)).toNat % 8 = 0)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    StepNeeds ((programJob p H flags ctx pl S F (need + 248) mark hashed sc C).next
      ⟨flags, version, ctx.signatureChecker none none, script⟩ pl') lib f.stack :=
  steps_needBy (j := (programJob p H flags ctx pl S base need mark hashed sc C).next
      ⟨flags, version, ctx.signatureChecker none none, script⟩ pl')
    (fun _ _ h => h.whole.inputs.image) (fun _ _ h => vm ▸ h.whole.inputs.spend) r user
    (P version pl' script ecdsa vm short) ecdsa
    (fun zero => ⟨fun _ _ h => h.whole.digest, fun _ _ h => vm ▸ h.whole.given (cached zero), wires,
      sums⟩) rfl list
    more (fun _ _ h => h.whole.inputs.allowed) fun K heap h => checks K heap h.whole.inputs.allowed

/-- The loop has what it needs for the end of the script that leaves the program. This is the output
script, or it is the redeem script of a P2SH input. -/
theorem exit_needs (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (P : ProgramPrices p H flags ctx pl S base need f mark hashed sc C)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c) {script : List UInt8} (vm : pl'.vm = pl.vm)
    (place : Precedes pl'.index pl'.count mark) :
    ExitNeeds ((programJob p H flags ctx pl S F (need + 248) mark hashed sc C).next
      ⟨flags, .base, ctx.signatureChecker none none, script⟩ pl') lib f.stack f.stack f.hash f.stack
      f.hash (2 * F) c := by
  have first := P .base pl [] nofun rfl (by simp)
  have deep : 2200 + f.stack ≤ need := first.deep
  have le : base ≤ F := (Nat.le_add_right _ _).trans (more 0 (by decide))
  have small (n : Nat) (le' : n ≤ 128) : 4 * H.charge 24 + H.charge 1 + H.charge n ≤ base :=
    first.small n le'
  have digest : H.charge 32 + H.charge 20 + f.hash ≤ base := first.digest
  exact {
    check := fun _ _ h => h.whole.inputs.image.final r
    tools := fun _ _ h => {
      image := h.whole.image
      code := h.whole.verify.codes _ (by simp [programCodes])
      calls := {
        makes := (r.signing (fun _ => False) fun _ => 0).makes
        slices := (r.signing (fun _ => False) fun _ => 0).slices
        compares := (r.signing (fun _ => False) fun _ => 0).compares
        boxes := (r.signing (fun _ => False) fun _ => 0).boxes
        concats := r.joins
        grows := calls.scripts
        hashes := r.hash160 }
      error := h.whole.inputs.image.error r
      needs := h.whole.inputs.image.stack r
      pay := h.whole.verify.pay calls
      sha := r.sums
      shaCode := h.whole.verify.codes _ (by simp [programCodes]) }
    prices := {
      script := by
        have := small 3 (by decide)
        change H.charge 3 + H.charge 24 + H.charge 32 ≤ 2 * F
        omega
      message := fun n le' => by
        have := small n le'
        change H.charge n + H.charge 24 ≤ 2 * F
        omega
      stack := copy }
    deep := by
      change 232 + f.stack ≤ need + 248 ∧ 744 + f.stack ≤ need + 248 ∧
        392 + f.stack ≤ need + 248
      omega
    place := ⟨mark, place, fun _ _ h => vm ▸ h.whole.inputs.spend.mark⟩ }

/-- The loop has everything it needs for the script that leaves a version-zero program. This is the
output script, or it is the redeem script of a P2SH input. -/
theorem program_needsBy (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire)
    (user : Canonical p) (P : ProgramPrices p H flags ctx pl S base need f mark hashed sc C)
    (cached : hashed) (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c) {script : List UInt8} (vm : pl'.vm = pl.vm)
    (place : Precedes pl'.index pl'.count mark)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    ProgramNeeds ((programJob p H flags ctx pl S F (need + 248) mark hashed sc C).next
      ⟨flags, .base, ctx.signatureChecker none none, script⟩ pl') lib f.stack f.stack f.stack f.hash
      f.stack f.hash (2 * F) c where
  toExitNeeds := exit_needs r calls P more copy vm place
  steps table text room script main rows lined short :=
    program_stepsBy (version := .witnessV0) r wires sums user P more nofun (fun _ => cached) vm
      short
      ⟨by have := place.last.2; change pl'.count + 1 < 2 ^ 63; omega, by
        change (table + word (24 * _)).toNat % 8 = 0
        rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
        omega⟩ checks
  presses rate grows price table text room script main rows := by
    have first := P .base pl [] nofun rfl (by simp)
    have small (n : Nat) (le' : n ≤ 128) : 4 * H.charge 24 + H.charge 1 + H.charge n ≤ base :=
      first.small n le'
    have nine : base + (H.charge 9 + H.charge 24) ≤ F := more 9 (by decide)
    refine pressing_of (F := F)
      (j := (((programJob p H flags ctx pl S base need mark hashed sc C).next
      ⟨flags, .base, ctx.signatureChecker none none, []⟩ pl').witness table text room script).moved
        main rows) (fun _ _ h => h.whole.inputs.image) r first.deep grows (fun n le' => ?_)
      fun k le' => ?_
    · have := small n le'
      change H.charge n + H.charge 24 ≤ F + _
      omega
    · have dear : H.charge (24 * k) ≤ (k + 1) * rate := price.2 k
      have := Nat.mul_le_mul_right rate (show k + 1 ≤ 2 * rows + 1 from Nat.succ_le_succ le')
      change H.charge 9 + H.charge (24 * k) ≤ F + (2 * rows + 1) * rate
      omega

/-- Step does what the Script rule says in every script of the spend. -/
theorem program_steps {version : SigVersion} {script : List UInt8}
    (r : Runtime p lib H f) (wires : WireCalls p lib H f.stack f.wire)
    (sums : ShaCalls p lib H f.stack f.wire) (user : Canonical p)
    (P : ProgramPrices p H flags ctx pl S base need f mark hashed)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F) (ecdsa : version ≠ .tapscript)
    (cached : version = .witnessV0 → hashed)
    (vm : pl'.vm = pl.vm) (short : script.length ≤ 10000)
    (list : pl'.count < 2 ^ 63 ∧ (pl'.table + word (24 * pl'.index)).toNat % 8 = 0) :
    StepNeeds ((programJob p H flags ctx pl S F (need + 248) mark hashed).next
      ⟨flags, version, ctx.signatureChecker none none, script⟩ pl') lib f.stack :=
  program_stepsBy r wires sums user P more ecdsa cached vm short list
    fun K heap _ => (r.signing K heap).checks

/-- The loop has everything it needs for the script that leaves a version-zero program. This is the
output script, or it is the redeem script of a P2SH input. -/
theorem program_needs (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (wires : WireCalls p lib H f.stack f.wire) (sums : ShaCalls p lib H f.stack f.wire)
    (user : Canonical p) (P : ProgramPrices p H flags ctx pl S base need f mark hashed)
    (cached : hashed) (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c) {script : List UInt8} (vm : pl'.vm = pl.vm)
    (place : Precedes pl'.index pl'.count mark) :
    ProgramNeeds ((programJob p H flags ctx pl S F (need + 248) mark hashed).next
      ⟨flags, .base, ctx.signatureChecker none none, script⟩ pl') lib f.stack f.stack f.stack f.hash
      f.stack f.hash (2 * F) c :=
  program_needsBy r calls wires sums user P cached more copy vm place
    fun K heap _ => (r.signing K heap).checks

/-- The loop has what it needs for the change from the input script to the output script. -/
theorem program_turns (r : Runtime p lib H f) (two : pl.count = 2) (tap : pl.tap = 0) (rows :
    pl.rows = 1003) (deep : 2200 + f.stack ≤ need) (parsed : ∀ k < 2, Spend.Parses (S k).1) :
    TurnNeeds (programJob p H flags ctx pl S F (need + 248) mark hashed sc C) lib f.stack S where
  code _ _ h := h.whole.inputs.image.step
  loop _ _ h := h.whole.inputs.image.text (by simp [loopTexts])
  clear _ _ h := h.whole.inputs.image.clear r
  error _ _ h := h.whole.inputs.image.error r
  deep := by change 208 + f.stack ≤ need + 248 ∧ 272 ≤ need + 248; omega
  few := by change pl.count < 2 ^ 61; omega
  version _ _ h := h.whole.inputs.spend.version
  entry _ _ h := h.whole.inputs.entry
  parsed := two ▸ parsed
  base := ⟨rfl, tap⟩
  rows := rows

end BtcLean.Impl.ISA.X86.Loop
