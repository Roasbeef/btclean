import BtcLean.Impl.ISA.RV64.MultisigFinished
import BtcLean.Impl.ISA.RV64.MultisigParsed

/-!
  # The walk of btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * From the head of the walk every run reaches the end of the walk with the
    answer of the Script rule, or the opcode returns an error and the Script
    rule fails.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item Call Turn answerFrom Signs)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src rec : Word} {depth cap : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost more wireFee n i j : Nat} {flags : Script.Flags} {ctx : SpendContext}
  {script code : List UInt8} {start : Memory} {recs : List Word} {key sig : Item} {s : State}

/-- One pass of the walk. -/
theorem Head.pass
    (at_ : Head p H I sp depth c flags start keys sigs recs src cap code cost i j s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (turn : Turn c recs i j rec key sig)
    (signs : Signs ctx c index start)
    (segwit : c.witness = true → (∃ d, 576 + d ≤ depth ∧
      SegwitGiven p lib H d wireFee I ctx c.vm start) ∧ ¬WitnessScriptCode.KeyHash code)
    (codeParses : Spend.Parses code)
    (room : cost + passCost H S V wireFee c code.length start ≤ H.room start)
    (moves : Moves p lib) (alloc : Allocates p lib H)
    (make : Creates p lib H) (copies : Clone.Copies p lib H) (hashes : Digest.Hashes p lib H S)
    (boxes : Boxes p lib H) (parses : Ecdsa.Parses p lib H V)
    (verifies : Ecdsa.Verifies p lib H V) :
    Served p lib (Passed p H I sp depth c flags ctx start keys sigs recs src cap script code
      (cost + passCost H S V wireFee c code.length start) i j) s := by
  refine .block (at_.load env frame turn) fun t loaded => ?_
  by_cases none : sig.bytes = []
  · exact (loaded.empty env frame turn none).mono fun u ⟨next, head, same⟩ =>
      .inl ⟨next, head.raise (Nat.le_add_right _ _), same⟩
  obtain ⟨method, last⟩ : ∃ method, sig.bytes.getLast? = some method :=
    ⟨_, List.getLast?_eq_some_getLast none⟩
  refine .block (loaded.hold env frame turn last) fun u holding => ?_
  have finish : ∀ v, Parsed p H I sp depth c flags ctx start keys sigs recs src cap script code
      (cost + (H.charge 24 + V.fee)) i j key sig method v →
      Served p lib (Passed p H I sp depth c flags ctx start keys sigs recs src cap script code
        (cost + passCost H S V wireFee c code.length start) i j) v := fun v parsed => by
    rcases parsed with ⟨fine, asking⟩ | ⟨next, head, same⟩ | ⟨failed, err⟩
    · exact (asking.judge env frame turn last fine signs segwit codeParses
        (by unfold passCost; omega) room moves alloc make copies hashes parses verifies).mono
        fun w moved => .inl moved
    · exact .done (.inl ⟨next, head.raise (by unfold passCost; omega), same⟩)
    exact .done (.inr ⟨failed.raise (by unfold passCost; omega), err⟩)
  by_cases zero : readLE u.mem (rec + 25) 1 = 0
  · exact (holding.parse env frame turn none zero le_rfl (by unfold passCost at room; omega) boxes
      parses).bind finish
  exact .block (holding.known (ctx := ctx) env frame turn zero) fun v parsed =>
    finish v (parsed.raise (Nat.le_add_right _ _))

/-- The state after the walk. -/
def Walkout (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word)
    (depth : Nat) (c : Call) (flags : Script.Flags) (ctx : SpendContext) (start : Memory)
    (keys sigs : Word) (recs : List Word) (src : Word) (cap : Nat) (script code : List UInt8)
    (cost i j : Nat) (t : State) : Prop :=
  (∃ left, Finished p H I sp depth c flags start keys sigs recs src cap code cost left t ∧
    answerFrom c flags ctx script code i j = .ok (left == 0)) ∨
    Failed p H I sp depth c start cost t ∧
      ∃ err, answerFrom c flags ctx script code i j = .error err

/-- A higher bound on the heap use. -/
theorem Walkout.raise
    (h : Walkout p H I sp depth c flags ctx start keys sigs recs src cap script code cost i j s)
    (le : cost ≤ more) :
    Walkout p H I sp depth c flags ctx start keys sigs recs src cap script code more i j s := by
  rcases h with ⟨left, done, same⟩ | ⟨failed, err⟩
  · exact .inl ⟨left, { done with memory := done.memory.raise le }, same⟩
  exact .inr ⟨failed.raise le, err⟩

/-- The walk ends at once. -/
theorem Head.stop
    (at_ : Head p H I sp depth c flags start keys sigs recs src cap code cost i j s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (over : c.sigs.length = i ∨ c.keys.length - j < c.sigs.length - i) :
    CheckedArrives p s (Walkout p H I sp depth c flags ctx start keys sigs recs src cap script code
      cost i j) := by
  obtain ⟨pc, thread, walk, used, h, le⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc thread walk used h
  subst pc
  have few := frame.counts
  have seat := env.seat h.paused.frame frame
  by_cases none : c.sigs.length = i
  · obtain ⟨u, path, pc1, sp1, g1, wide, self, rest, mem1⟩ := walkDone (r := r) seat walk
      (by rw [word_int (by omega)]; omega)
    refine ⟨u, path, .inl ⟨c.sigs.length - i, ⟨pc1, sp1, g1.trans thread, self, wide, rest,
      Nat.sub_le _ _, by rw [mem1]; exact h⟩, ?_⟩⟩
    unfold answerFrom
    rw [List.drop_of_length_le (by simp; omega), List.map_nil, Spend.resume_nil, none,
      Nat.sub_self]
    rfl
  have short := over.resolve_left none
  have less : word (c.keys.length - j + 1) + -1 = word (c.keys.length - j) := word_pred _
  obtain ⟨u, path, pc1, sp1, g1, wide, self, rest, mem1⟩ := walkShort (r := r) seat walk
    (by rw [word_int (by omega)]; omega)
    (by rw [less, word_int (by omega), word_int (by omega)]; omega)
  refine ⟨u, path, .inl ⟨c.sigs.length - i, ⟨pc1, sp1, g1.trans thread, self, wide, rest,
    Nat.sub_le _ _, by rw [mem1]; exact h⟩, ?_⟩⟩
  unfold answerFrom
  rw [Spend.resume_short (by simpa using short)]
  exact congrArg _ (beq_eq_false_iff_ne.mpr (by omega)).symm

/-- The walk to its end. -/
theorem Head.walk
    (at_ : Head p H I sp depth c flags start keys sigs recs src cap code cost i j s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (all : recs.length = c.sigs.length)
    (signs : Signs ctx c index start)
    (segwit : c.witness = true → (∃ d, 576 + d ≤ depth ∧
      SegwitGiven p lib H d wireFee I ctx c.vm start) ∧ ¬WitnessScriptCode.KeyHash code)
    (codeParses : Spend.Parses code)
    (left : c.keys.length - j = n)
    (room : cost + n * passCost H S V wireFee c code.length start ≤ H.room start)
    (moves : Moves p lib) (alloc : Allocates p lib H)
    (make : Creates p lib H) (copies : Clone.Copies p lib H) (hashes : Digest.Hashes p lib H S)
    (boxes : Boxes p lib H) (parses : Ecdsa.Parses p lib H V)
    (verifies : Ecdsa.Verifies p lib H V) :
    Served p lib (Walkout p H I sp depth c flags ctx start keys sigs recs src cap script code
      (cost + n * passCost H S V wireFee c code.length start) i j) s := by
  induction n generalizing i j cost s with
  | zero =>
    have := at_.limit
    exact .block (at_.stop env frame (by omega)) fun t out => .done (by simpa using out)
  | succ n ih =>
    have limit := at_.limit
    by_cases over : c.sigs.length = i ∨ c.keys.length - j < c.sigs.length - i
    · exact .block (at_.stop env frame over) fun t out => .done (out.raise (Nat.le_add_right _ _))
    have turn : Turn c recs i j (recs[i]'(by omega)) (c.keys.reverse[j]'(by simp; omega))
        (c.sigs.reverse[i]'(by simp; omega)) :=
      ⟨List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, List.getElem?_eq_getElem _,
        by omega⟩
    rw [Nat.succ_mul] at room ⊢
    refine (at_.pass env frame turn signs segwit codeParses (by omega) moves alloc make copies
      hashes boxes parses verifies).bind fun t passed => ?_
    rcases passed with ⟨next, head, same⟩ | ⟨failed, err⟩
    · have rest := ih head (by omega) (by omega)
      unfold Walkout at rest ⊢
      rw [same]
      rwa [show cost + (n * passCost H S V wireFee c code.length start +
        passCost H S V wireFee c code.length start) =
          cost + passCost H S V wireFee c code.length start +
            n * passCost H S V wireFee c code.length start by omega]
    exact .done (.inr ⟨failed.raise (by omega), err⟩)

end BtcLean.Impl.ISA.RV64.Multisig
