import BtcLean.Impl.ISA.HeapWork
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Script.Interpreter.Signature

/-!
  # The execution data of a tapscript between two opcodes on x86-64

  Core keeps two parts of the interpreter state of a tapscript in the
  execution data of the caller: the position of the last OP_CODESEPARATOR
  and the signature budget. The object also has a field for the hash of the
  output that SINGLE signs. The first check of such a signature fills it.

  Checked claims:
  * `ExecHeld.move`: the facts survive every step that keeps these bytes.
  * `ExecHeld.read`, `ExecHeld.argument`: the other fields have the values
    from the start of the call.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState)
open BtcLean.Script.Interpreter (codeSeparatorPosition)
open ShaReply (argument)

/-- The fields of the execution data that EvalScript does not change: the
hash of the leaf at 0 and the annex at 40. The byte at 32 says that the hash
is set. -/
def execStill : List (Word × Nat) := [(0#64, 33), (34#64, 2), (40#64, 40)]

/-- The execution data at `exec` agrees with the reference state `s`. The
memory `start` is the one at the entry of EvalScript, and `single` is the hash
of the output that SINGLE signs. -/
structure ExecHeld (start m : Memory) (exec : Word) (single : Option (List UInt8))
    (s : ExecState) : Prop where
  /-- The position of the last OP_CODESEPARATOR is set. -/
  ready : readLE m (exec + 33#64) 1 = 1
  /-- This position, or `0xffffffff` if there is none. -/
  separator : readLE m (exec + 36#64) 4 = word (codeSeparatorPosition s).toNat
  /-- The signature budget as a signed word. -/
  budget : readLE m (exec + 80#64) 8 = BitVec.ofInt 64 s.validationWeight
  /-- The field for the hash of the signed output is empty or filled. -/
  filled : ∀ hash, single = some hash → readLE m (exec + 120#64) 1 = 0 ∨
    readLE m (exec + 120#64) 1 = 1 ∧ argument m (exec + 88#64) 32#64 = hash
  /-- The other fields are those of the caller. -/
  still : ∀ z ∈ execStill, ∀ x, Hits (exec + z.1, z.2) x → m x = start x

variable {ok : Word → Prop} {H : Heap ok} {start m heap : Memory} {a exec : Word} {n : Nat}
  {rs : List (Word × Nat)} {single : Option (List UInt8)} {s s' : ExecState}

/-- A read of equal bytes. -/
theorem sameRead (same : ∀ x, Hits (a, n) x → heap x = m x) : readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih fun x hit => same x (Nat.lt_succ_of_lt hit)]
    exact congrArg (fun b : BitVec 8 => readLE m a n ||| (b.zeroExtend 64 <<< (8 * n)))
      (same _ (hits_offset (Nat.lt_succ_self n)))

/-- A list of equal bytes. -/
theorem sameArgument {len : Word} (same : ∀ x, Hits (a, len.toNat) x → heap x = m x) :
    argument heap a len = argument m a len := by
  unfold argument
  congr 1
  funext i
  rw [same _ (hits_offset i.isLt)]

/-- The facts hold in every memory with the same bytes, for every state with
the same separator and the same budget. -/
theorem ExecHeld.move (h : ExecHeld start m exec single s)
    (same : ∀ x, Hits (exec, 121) x → heap x = m x)
    (position : codeSeparatorPosition s' = codeSeparatorPosition s)
    (weight : s'.validationWeight = s.validationWeight) :
    ExecHeld start heap exec single s' := by
  have part (o : Word) (n : Nat) (fit : o.toNat + n ≤ 121) :
      ∀ x, Hits (exec + o, n) x → heap x = m x := fun x hit =>
    same x (Part.at_ (s := (exec, 121)) o n fit x hit)
  refine ⟨(sameRead (part 33#64 1 (by decide))).trans h.ready, ?_, ?_, fun hash is => ?_,
    fun z mem x hit => ?_⟩
  · rw [position]
    exact (sameRead (part 36#64 4 (by decide))).trans h.separator
  · rw [weight]
    exact (sameRead (part 80#64 8 (by decide))).trans h.budget
  · rw [sameRead (part 120#64 1 (by decide)), sameArgument (part 88#64 32 (by decide))]
    exact h.filled hash is
  · have fit : ∀ z ∈ execStill, z.1.toNat + z.2 ≤ 121 := by decide
    exact (part z.1 z.2 (fit z mem) x hit).trans (h.still z mem x hit)

/-- Stores elsewhere change nothing here. -/
theorem ExecHeld.changes (h : ExecHeld start m exec single s) (keep : Changes rs m heap)
    (gap : ∀ r ∈ rs, Apart r (exec, 121)) : ExecHeld start heap exec single s :=
  h.move (fun x hit => keep x (outside_iff.mpr fun r mem own => gap r mem x own hit)) rfl rfl

/-- Neither do steps that change only other bytes in use. -/
theorem ExecHeld.keeps (h : ExecHeld start m exec single s) (keep : H.Keeps rs m heap)
    (own : H.Owned m exec 121) (gap : ∀ r ∈ rs, Apart r (exec, 121)) :
    ExecHeld start heap exec single s :=
  h.move (fun x hit => (keep x (Heap.Owned.hit (r := (exec, 121)) own hit)
    (outside_iff.mpr fun r mem other => gap r mem x other hit)).1) rfl rfl

/-- A field that EvalScript does not change has the value from the start. -/
theorem ExecHeld.read (h : ExecHeld start m exec single s) (o : Word) (n : Nat)
    (fit : ∃ z ∈ execStill, (o - z.1).toNat + n ≤ z.2) :
    readLE m (exec + o) n = readLE start (exec + o) n := by
  obtain ⟨z, mem, fits⟩ := fit
  exact sameRead fun x hit => h.still z mem x (Part.offsets fits x hit)

/-- So does a list of bytes in such a field. -/
theorem ExecHeld.argument (h : ExecHeld start m exec single s) (o len : Word)
    (fit : ∃ z ∈ execStill, (o - z.1).toNat + len.toNat ≤ z.2) :
    argument m (exec + o) len = argument start (exec + o) len := by
  obtain ⟨z, mem, fits⟩ := fit
  exact sameArgument fun x hit => h.still z mem x (Part.offsets fits x hit)

end BtcLean.Impl.ISA.X86.Interpreter
