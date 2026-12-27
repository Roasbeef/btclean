import BtcLean.Impl.ISA.X86.LoopLegacy
import BtcLean.Impl.ISA.X86.LoopPlugged
import BtcLean.Impl.ISA.X86.LoopSpendJob

/-!
  # btcd's Execute for every legacy spend on x86-64

  This is the end result for the script loop. The input script and the output
  script are arbitrary, and every opcode is covered. No opcode proof is assumed.
  The assumptions are the program in memory, the engine with its transaction and
  its scripts, the contracts of the library, and enough stack and heap.

  Checked claims:
  * Execute returns nil if and only if the Script rule for spends before P2SH
    accepts the input script and the output script.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext verifyLegacy)

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {flags : Script.Flags}
  {ctx : SpendContext} {pl : Place} {S : Scripts} {base F need : Nat} {w : Turn} {link : Word}
  {s : State}

/-- Step does what the Script rule says in every script of the spend. -/
theorem spend_steps {i : Nat} (r : Runtime p lib H f) (user : Canonical p)
    (P : Prices ((spendJob p H flags ctx pl S base need).script S i) f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F) (few : pl.count < 2 ^ 63)
    (lined : (pl.table + word (24 * i)).toNat % 8 = 0) :
    StepNeeds ((spendJob p H flags ctx pl S F (need + 248)).script S i) lib f.stack where
  code _ _ h := h.image.step
  error _ _ h := h.image.error r
  runs := execute_every (obligations (j := (spendJob p H flags ctx pl S base need).script S i)
    (fun _ _ h => h.image) (fun _ _ h => h.spend) r user P nofun nofun rfl ⟨few, lined⟩
    more)
    fun _ _ h => h.image.executes
  deep := by
    have : 2200 + f.stack ≤ need := P.deep
    change 112 ≤ need + 248 ∧ f.stack ≤ need + 248
    omega
  few := few

/-- Execute returns the verdict of the Script rule for any two scripts. -/
theorem execute_spend (r : Runtime p lib H f) (two : pl.count = 2) (tap : pl.tap = 0) (rows :
    pl.rows = 1003) (P : ∀ i < 2, Prices ((spendJob p H flags ctx pl S base need).script S i) f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (parsed : ∀ i < 2, Spend.Parses (S i).1) (some : (S 0).1 = [] → (S 1).1 ≠ [])
    (size : (S 0).1.length ≤ 10000 ∧ (S 1).1.length ≤ 10000)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : budget S F (H.charge 24) (nextIndex S 0 2 + 1) 2 + 2 * H.charge 24 ≤ w.spare)
    (h : Called ((spendJob p H flags ctx pl S F (need + 248)).script S (nextIndex S 0 2)) w link s)
    (plain : readLE s.mem (pl.vm + 392) 8 = 0) :
    Served p lib (Returned (spendJob p H flags ctx pl S F (need + 248)) w link
      (verifyLegacy flags (ctx.signatureChecker none none) (S 0).1 (S 1).1 = .ok ()) s) s := by
  have facts : SpendInputs p ctx pl S w.I s.mem := h.ready.extra
  have user := facts.image.signing.user
  have lined (i : Nat) : (pl.table + word (24 * i)).toNat % 8 = 0 := by
    have := (facts.entry 0 (by omega)).lined
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have deep : 2200 + f.stack ≤ need := (P 0 (by decide)).deep
  refine execute_legacy (j := spendJob p H flags ctx pl S F (need + 248)) (d := f.stack) two
    (fun i lt => spend_steps r user (P i lt) more (by omega) (lined i)) ?_
    (fun _ _ h => h.image.final r) (fun _ _ h => h.image.text (by simp [loopTexts]))
    (fun _ _ h => h.spend.mark) some size le_rfl fresh top rich h plain
  exact {
    code := fun _ _ h => h.image.step
    loop := fun _ _ h => h.image.text (by simp [loopTexts])
    clear := fun _ _ h => h.image.clear r
    error := fun _ _ h => h.image.error r
    deep := by change 208 + f.stack ≤ need + 248 ∧ 272 ≤ need + 248; omega
    few := by change pl.count < 2 ^ 61; omega
    version := fun _ _ h => h.spend.version
    entry := fun _ _ h => h.entry
    parsed := by change ∀ i < pl.count, _; rw [two]; exact parsed
    base := ⟨rfl, tap⟩
    rows := rows }

end BtcLean.Impl.ISA.X86.Loop
