import BtcLean.Impl.ISA.X86.MultisigChecked
import BtcLean.Impl.ISA.X86.MultisigFinished
import BtcLean.Impl.ISA.X86.MultisigParsing

/-!
  # The walk of btcd's opcodeCheckMultiSig on x86-64

  Every pass uses one key and counts at most one signature. The walk ends when
  no signature is left, or when more signatures than keys are left.

  Checked claims:
  * The walk ends with the answer of the Script rule for the signatures and the
    keys, or the opcode returns an error and the Script rule fails.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call Item Turn answerFrom Signs)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {C : Word → Prop} {sp g rec : Word}
  {depth i j n index cost more fee hashFee checkFee wireFee : Nat} {c : Call} {cur : Cursor}
  {flags : Script.Flags} {ctx : SpendContext} {script : List UInt8} {start first : Memory}
  {t : Taken} {key sig : Item} {s : State}

/-- One pass of the walk. -/
theorem Head.pass (at_ : Head p H I sp depth c flags start first t cost i j s)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C) (canonical : c.back.toNat < 2 ^ 47)
    (turn : Turn c t.recs i j rec key sig) (signs : Signs ctx c index start)
    (segwit : c.witness = true → (∃ d, 8 + (600 + d) ≤ depth ∧
      SegwitGiven p lib H d wireFee I ctx c.vm start) ∧ ¬WitnessScriptCode.KeyHash t.code)
    (parses : Spend.Parses t.code) (cached : writerAssert.Cached p H first)
    (room : cost + passCost H fee hashFee checkFee wireFee c t.code.length start ≤ H.room first) :
    Served p lib (Passed p H I sp depth c flags ctx start first t script
      (cost + passCost H fee hashFee checkFee wireFee c t.code.length start) i j) s := by
  unfold passCost at room ⊢
  refine .block (at_.load env needs.code needs.user turn) fun u loaded => ?_
  by_cases none : sig.bytes = []
  · exact (loaded.empty env needs turn none).mono fun v moved => .inl (moved.weaken (by omega))
  obtain ⟨method, last⟩ : ∃ method, sig.bytes.getLast? = some method :=
    ⟨_, List.getLast?_eq_some_getLast none⟩
  refine Served.block (loaded.hold env needs.code needs.user turn last) fun v holding => ?_
  have finish : ∀ v, Parsed p H I sp depth c flags ctx start first t script
      (cost + (H.charge 24 + fee)) i j key sig method v →
      Served p lib (Passed p H I sp depth c flags ctx start first t script
        (cost + (H.charge 24 + fee + (fee + (digestCost H hashFee wireFee c t.code.length
          start + checkFee)))) i j) v := fun v parsed => by
    rcases parsed with ⟨fine, asking⟩ | passed
    · exact (asking.judge env needs turn last fine signs segwit parses cached (by omega)).mono
        fun w moved => .inl (moved.weaken (by omega))
    exact .done (passed.weaken (by omega))
  by_cases zero : readLE v.mem (rec + 25) 1 = 0
  · exact (holding.parse env needs canonical turn none zero (by omega)).bind finish
  refine Served.block (holding.known (ctx := ctx) (script := script) needs turn zero)
    fun w parsed => finish w ?_
  rcases parsed with ⟨fine, asking, h⟩ | passed
  · exact .inl ⟨fine, asking, h.weaken (Nat.le_add_right _ _)⟩
  exact .inr (passed.weaken (Nat.le_add_right _ _))

/-- The state after the walk. -/
def Walkout (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (ctx : SpendContext) (start first : Memory) (t : Taken)
    (script : List UInt8) (cost i j : Nat) (u : State) : Prop :=
  (∃ left, Finished p H I sp depth c flags start first t cost left u ∧
    answerFrom c flags ctx script t.code i j = .ok (left == 0)) ∨
    Failed p H I sp depth c start first cost u ∧
      ∃ err, answerFrom c flags ctx script t.code i j = .error err

/-- A higher bound on the heap use. -/
theorem Walkout.weaken (h : Walkout p H I sp depth c flags ctx start first t script cost i j s)
    (le : cost ≤ more) : Walkout p H I sp depth c flags ctx start first t script more i j s := by
  rcases h with ⟨left, done, same⟩ | ⟨failed, err⟩
  · exact .inl ⟨left, { done with memory := done.memory.weaken le }, same⟩
  exact .inr ⟨failed.weaken le, err⟩

/-- The walk ends when no signature is left or when more signatures than keys
are left. -/
theorem endWalk (h : Kept p H layout sp g depth I start first (walkWords c t) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (run : Runs (here + 2252) sp g s) (regs : Walking c t i j s.regs)
    (few : c.keys.length ≤ 20 ∧ c.sigs.length ≤ c.keys.length)
    (over : c.sigs.length - i = 0 ∨ c.keys.length - j < c.sigs.length - i) :
    CheckedArrives p s fun u =>
      (Runs (if c.sigs.length - i = 0 then here + 3784 else here + 3757) sp g u ∧
        u.regs 0 = s.regs 0 ∧ u.regs 1 = s.regs 1) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have int {i : Nat} (small : i < 2 ^ 63) : (word i).toInt = i := word_signed small
  have pred : word (c.keys.length - j + 1) - 1 = word (c.keys.length - j) := by
    rw [← word_succ, BitVec.add_sub_cancel]
  have r1 := regs.counters.left
  have r8 := regs.counters.more
  refine from_pc run.pc ?_
  by_cases none : c.sigs.length - i = 0
  · rw [none] at r1
    rw [ite_eq_left none]
    go_step text run [r1]
    rw [ite_eq_left (by decide)]
    go_step text run []
    go_step text 3784 run []
    exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
      rfl, r1⟩, rfl⟩
  have short := over.resolve_left none
  rw [ite_eq_right none]
  go_step text run [r1]
  rw [ite_eq_right (by rw [int (by omega)]; simpa using none)]
  go_step text run [r8, r1, pred]
  rw [ite_eq_left (by
    rw [int (by omega), int (by omega)]
    simpa using short)]
  go_step text 3757 run [r1]
  rw [ite_eq_right (by rw [int (by omega)]; simpa using none)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    rfl, r1⟩, rfl⟩

/-- The walk ends at once. -/
theorem Head.stop (at_ : Head p H I sp depth c flags start first t cost i j s)
    (env : Env p I c cur index flags script start C)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (over : c.sigs.length = i ∨ c.keys.length - j < c.sigs.length - i) :
    CheckedArrives p s (Walkout p H I sp depth c flags ctx start first t script cost i j) := by
  obtain ⟨run, regs, h, le⟩ := at_
  refine arrives_mono (endWalk h.paused.stage.kept code run regs env.counts
    (over.imp_left fun same => by omega)) fun u ⟨⟨run, u0, u1⟩, eq⟩ => .inl
      ⟨c.sigs.length - i, ⟨run, u0.trans regs.engine, u1.trans regs.counters.left,
        Nat.sub_le _ _, eq ▸ h⟩, ?_⟩
  unfold answerFrom
  by_cases none : c.sigs.length = i
  · rw [List.drop_of_length_le (by simp; omega), List.map_nil, Spend.resume_nil, none,
      Nat.sub_self]
    rfl
  rw [Spend.resume_short (by simpa using over.resolve_left none)]
  exact congrArg _ (beq_eq_false_iff_ne.mpr (by omega)).symm

/-- The walk to its end. -/
theorem Head.walk (at_ : Head p H I sp depth c flags start first t cost i j s)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C) (canonical : c.back.toNat < 2 ^ 47)
    (all : t.recs.length = c.sigs.length) (signs : Signs ctx c index start)
    (segwit : c.witness = true → (∃ d, 8 + (600 + d) ≤ depth ∧
      SegwitGiven p lib H d wireFee I ctx c.vm start) ∧ ¬WitnessScriptCode.KeyHash t.code)
    (parses : Spend.Parses t.code) (cached : writerAssert.Cached p H first)
    (left : c.keys.length - j = n)
    (room : cost + n * passCost H fee hashFee checkFee wireFee c t.code.length start ≤
      H.room first) :
    Served p lib (Walkout p H I sp depth c flags ctx start first t script
      (cost + n * passCost H fee hashFee checkFee wireFee c t.code.length start) i j) s := by
  induction n generalizing i j cost s with
  | zero =>
    have := at_.limit
    exact .block (at_.stop env needs.code (by omega)) fun t out => .done (by simpa using out)
  | succ n ih =>
    have limit := at_.limit
    by_cases over : c.sigs.length = i ∨ c.keys.length - j < c.sigs.length - i
    · exact .block (at_.stop env needs.code over) fun t out =>
        .done (out.weaken (Nat.le_add_right _ _))
    have turn : Turn c t.recs i j (t.recs[i]'(by omega)) (c.keys.reverse[j]'(by simp; omega))
        (c.sigs.reverse[i]'(by simp; omega)) :=
      ⟨List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, List.getElem?_eq_getElem _,
        by omega⟩
    rw [Nat.succ_mul] at room ⊢
    refine (at_.pass env needs canonical turn signs segwit parses cached (by omega)).bind
      fun u passed => ?_
    rcases passed with ⟨next, head, same⟩ | ⟨failed, err⟩
    · have rest := ih head (by omega) (by omega)
      unfold Walkout at rest ⊢
      rw [same]
      rwa [show cost + (n * passCost H fee hashFee checkFee wireFee c t.code.length start +
        passCost H fee hashFee checkFee wireFee c t.code.length start) = cost +
          passCost H fee hashFee checkFee wireFee c t.code.length start +
          n * passCost H fee hashFee checkFee wireFee c t.code.length start by omega]
    exact .done (.inr ⟨failed.weaken (by omega), err⟩)

end BtcLean.Impl.ISA.X86.Multisig
