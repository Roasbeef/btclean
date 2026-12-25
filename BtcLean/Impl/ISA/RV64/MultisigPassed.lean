import BtcLean.Impl.ISA.RV64.MultisigFailed
import BtcLean.Impl.ISA.RV64.MultisigHashSite
import BtcLean.Impl.ISA.RV64.MultisigHead
import BtcLean.Impl.ISA.RV64.MultisigKept
import BtcLean.Impl.ISA.MultisigTurn
import BtcLean.Impl.ISA.RV64.MultisigWalk
import BtcLean.Impl.ISA.RV64.SegwitDigest

/-!
  # The ways out of one pass of the walk of btcd's RV64 opcodeCheckMultiSig

  A pass takes one key. It goes back to the head of the walk, or the opcode
  returns a script error because of the encoding of the signature.

  Checked claims:
  * The way back to the head gives the facts of the next pass.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item Call Seen answerFrom)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What the signature hash over a script code of `size` bytes takes from the
heap at most. -/
def digestCost (H : GoHeap) (S : Service) (wireFee : Nat) (c : Call) (size : Nat)
    (start : Memory) : Nat :=
  if c.witness then SegwitHash.cost H wireFee else Legacy.callCost H S size start (c.vm + 8)

/-- What one pass takes from the heap at most. -/
def passCost (H : GoHeap) (S V : Service) (wireFee : Nat) (c : Call) (size : Nat)
    (start : Memory) : Nat :=
  H.charge 24 + 3 * V.fee + digestCost H S wireFee c size start

/-- The frame words of one pass. -/
def passWords (c : Call) (keys sigs src : Word) (cap size i j : Nat) : List (Nat × Word) :=
  (224, word (c.sigs.length - i)) :: (200, word j) :: (232, word (c.keys.length - j)) ::
    (144, word i) :: walkWords c keys sigs src cap size

/-- The walk is at its head again, and the Script rule goes on from there. -/
def Moved (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (ctx : SpendContext) (start : Memory) (keys sigs : Word)
    (recs : List Word) (src : Word) (cap : Nat) (script code : List UInt8) (cost i j : Nat)
    (t : State) : Prop :=
  ∃ next, Head p H I sp depth c flags start keys sigs recs src cap code cost next (j + 1) t ∧
    answerFrom c flags ctx script code i j = answerFrom c flags ctx script code next (j + 1)

/-- The state after one pass that started with `i` matched signatures and `j`
used keys. -/
def Passed (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word)
    (depth : Nat) (c : Call) (flags : Script.Flags) (ctx : SpendContext) (start : Memory)
    (keys sigs : Word) (recs : List Word) (src : Word) (cap : Nat) (script code : List UInt8)
    (cost i j : Nat) (t : State) : Prop :=
  Moved p H I sp depth c flags ctx start keys sigs recs src cap script code cost i j t ∨
    Failed p H I sp depth c start cost t ∧
      ∃ err, answerFrom c flags ctx script code i j = .error err

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src : Word} {depth cap size : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost more i j next : Nat} {flags : Script.Flags} {script code : List UInt8}
  {start m : Memory} {r : Nat → Word} {l : List (Nat × Word)} {recs : List Word} {s : State}

/-- The number before a positive number. -/
theorem word_pred (n : Nat) : word (n + 1) + -1 = word n := by
  rw [← word_succ, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- The words of a pass as the walk reads them back. -/
theorem kept_of (words : FrameWords m sp (passWords c keys sigs src cap size i j)) :
    Kept sp c.vm src (word size) (word cap) keys sigs (word c.keys.length)
      (word c.sigs.length) (word i) (word (c.sigs.length - i)) (word (c.keys.length - j))
      (word j) m where
  count := words.get rfl
  index := words.get rfl
  length := words.get rfl
  room := words.get rfl
  total := words.get rfl
  used := words.get rfl
  left := words.get rfl
  more := words.get rfl
  sigs := words.get rfl
  source := words.get rfl
  keys := words.get rfl
  engine := words.get rfl

/-- The way back to the head of the walk. -/
theorem Walked.back
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost
      (walkWords c keys sigs src cap code.length) s.mem)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (pc : s.pc = btcdRV64OpCheckMultiSigBase + 1568) (thread : s.regs 27 = c.thread)
    (walk : Walking sp c.vm src (word code.length) (word cap) keys sigs (word c.keys.length)
      (word c.sigs.length) (word i) (word (c.sigs.length - i)) (word (c.keys.length - j)) s.regs)
    (used : s.regs 20 = word j) (few : i ≤ c.sigs.length) (lt : j < c.keys.length) :
    CheckedArrives p s (Head p H I sp depth c flags start keys sigs recs src cap code cost i
      (j + 1)) := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at h pc thread walk used
  subst pc
  obtain ⟨t, path, pc1, g1, walk1, t13, mem1⟩ := walkBack (r := r)
    (env.seat h.paused.frame frame) walk
  refine ⟨t, path, pc1, g1.trans thread, ?_, ?_, mem1 ▸ h, few, lt⟩
  · rw [show c.keys.length - (j + 1) + 1 = c.keys.length - j by omega]
    exact walk1
  rw [t13, used, word_succ]

end BtcLean.Impl.ISA.RV64.Multisig
