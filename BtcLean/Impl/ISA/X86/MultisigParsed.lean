import BtcLean.Impl.ISA.X86.EncodingRun
import BtcLean.Impl.ISA.X86.MultisigNeeds
import BtcLean.Impl.ISA.X86.MultisigPassed
import BtcLean.Impl.ISA.X86.MultisigSubmit

/-!
  # The signature of a pair in btcd's opcodeCheckMultiSig on x86-64

  The first pass over a signature checks its encoding and parses it. Later
  passes use the marks in the record. An empty signature matches no key.

  Checked claims:
  * A signature that breaks a DER rule makes the opcode return an error, and
    the Script rule fails too.
  * A signature that is empty or does not parse matches no key.
  * Otherwise the opcode asks about the key.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call Item Turn answerFrom marked_changes)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (keyEncoding_run signatureEncoding_run)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {C : Word → Prop} {sp ret rec : Word}
  {depth i j index cost more off fee hashFee checkFee : Nat} {c : Call} {cur : Cursor}
  {flags : Script.Flags} {ctx : SpendContext} {script : List UInt8} {start first m : Memory}
  {t : Taken} {key sig : Item} {s u : State} {method : UInt8} {l : Segwit.Fields}
  {kind : BitVec 32}

/-- The opcode asks about the key, or the pass is over. -/
def Parsed (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (ctx : SpendContext) (start first : Memory) (t : Taken)
    (script : List UInt8) (cost i j : Nat) (key sig : Item) (method : UInt8) (u : State) : Prop :=
  Spend.derFault flags sig.bytes = none ∧
      Asking p H I sp depth c flags start first t cost i j key sig method u ∨
    Passed p H I sp depth c flags ctx start first t script cost i j u

/-- The words of the walk are words of each pass. -/
theorem walk_pass : ∀ q ∈ walkWords c t, q ∈ passWords c t i j :=
  fun _ mem => .tail _ (.tail _ (.tail _ (.tail _ mem)))

/-- The words of a pass are words of each pass over a signature that is not
empty. -/
theorem pass_hold : ∀ q ∈ passWords c t i j, q ∈ holdWords c t i j key sig kind :=
  fun _ mem => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ mem))))))

/-- The check of the encoding of a key accepts every key. -/
theorem key_checked (h : Walked p H I sp depth c flags start first t cost l m)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (enters : Enters btcdAMD64CheckPubKeyEncodingBase ret sp c.thread m u)
    (canonical : ret.toNat < 2 ^ 47) (self : u.regs 0 = c.vm)
    (size : u.regs 1 = word key.bytes.length)
    (avoid : Segwit.Avoid (l ++ buffers (saved m sp)) [(0, 32)] layout.top) :
    Served p lib (fun v => (Runs ret sp c.thread v ∧ v.regs 0 = 0) ∧
      Walked p H I sp depth c flags start first t cost l v.mem) u := by
  obtain ⟨d, fits, checks⟩ := needs.checks
  have k := h.paused.begin
  have at_ := env.source h.paused.frame (k := 0) (n := 4) (by decide)
  rw [show c.vm + BitVec.ofNat 64 0 = c.vm from BitVec.add_zero _] at at_
  have bits := (k.entered enters needs.deep).word at_
  refine (keyEncoding_run (enters.enter k.frame checks.key fits (by decide) canonical) checks
    (by omega) size (self ▸ k.passes enters fits (by decide) at_)
    (by rw [self, bits]; exact (env.flags_now needs.user h.paused.frame).2)).mono
    fun v ⟨back, out, effect⟩ => ?_
  exact ⟨⟨enters.back back, out.1⟩,
    (h.replied enters needs.deep effect avoid (by decide)).2⟩

/-- The way back to the head of the walk after a pair that does not match. -/
theorem Walked.skip (h : Walked p H I sp depth c flags start first t cost l s.mem)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (turn : Turn c t.recs i j rec key sig) (sub : ∀ q ∈ passWords c t i j, q ∈ l)
    (run : Runs (here + word off) sp c.thread s) (place : off ∈ [2815, 2967, 3549])
    (same : answerFrom c flags ctx script t.code i j =
      answerFrom c flags ctx script t.code i (j + 1)) :
    Served p lib (Moved p H I sp depth c flags ctx start first t script cost i j) s := by
  have h := h.forget sub
  refine .block (reload h.paused.stage.kept needs.code needs.user run place)
    fun u ⟨⟨run, regs, used⟩, eq⟩ => ?_
  rw [← eq] at h
  exact .block (h.back needs.code needs.user walk_pass run regs used (Nat.le_of_lt turn.first)
    turn.second) fun v head => .done ⟨i, head, same⟩

/-- The pass over an empty signature. -/
theorem Loaded.empty (at_ : Loaded p H I sp depth c flags start first t cost i j rec key sig s)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (turn : Turn c t.recs i j rec key sig) (none : sig.bytes = []) :
    Served p lib (Moved p H I sp depth c flags ctx start first t script cost i j) s := by
  obtain ⟨run, regs, r7, r2, r9, ⟨r10, r0, r6⟩, h⟩ := at_
  rw [ite_eq_left (by rw [none]; rfl)] at run
  refine .block (askEmpty h.paused.begin needs.code needs.user needs.deep run r0)
    fun u ⟨enters, u0, u1⟩ => ?_
  refine (key_checked h env needs enters (of_decide_eq_true rfl) u0 u1
    (of_decide_eq_true rfl)).bind fun v ⟨⟨run, good⟩, h⟩ => ?_
  refine Served.block (passEmpty h.paused.begin needs.code run good) fun w ⟨run, eq⟩ => ?_
  rw [← eq] at h
  exact h.skip needs turn (fun _ mem => mem) run (by simp)
    (turn.unmatched (.inl none) (by rw [none]; exact ctx.checkEcdsa_nil ..))

/-- An earlier pass has parsed the signature. -/
theorem Holding.known
    (at_ : Holding p H I sp depth c flags start first t cost i j rec key sig method s)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (turn : Turn c t.recs i j rec key sig) (ne : readLE s.mem (rec + 25) 1 ≠ 0) :
    CheckedArrives p s (Parsed p H I sp depth c flags ctx start first t script cost i j key sig
      method) := by
  obtain ⟨run, regs, r7, r2, -, r10, h⟩ := at_
  rw [ite_eq_right ne] at run
  obtain ⟨-, fine, bit⟩ :=
    (h.tables.held i rec sig turn.record turn.sig).state.resolve_left ne
  rw [bit] at run
  cases ok : Spend.signatureParses sig.bytes.dropLast with
  | false =>
    rw [ok, ite_eq_left (by simp)] at run
    have same := turn.unmatched (ctx := ctx) (code := t.code) (script := script) (.inr fine)
      (Spend.checkEcdsa_unparsed (.inr ok))
    exact arrives_mono (h.back needs.code needs.user (fun q mem => pass_hold q (walk_pass q mem))
      run regs r7 (Nat.le_of_lt turn.first) turn.second) fun v head => .inr (.inl ⟨i, head, same⟩)
  | true =>
    rw [ok, ite_eq_right (by decide)] at run
    have h47 : s.pc.toNat < 2 ^ 47 := by
      rw [run.pc]
      decide
    exact ⟨h47, s, .refl, .inl ⟨fine, ⟨run, r10⟩, h⟩⟩

end BtcLean.Impl.ISA.X86.Multisig
