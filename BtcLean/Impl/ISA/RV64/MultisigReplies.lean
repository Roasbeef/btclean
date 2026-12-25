import BtcLean.Impl.ISA.RV64.EncodingRun
import BtcLean.Impl.ISA.RV64.MultisigChecked
import BtcLean.Impl.ISA.RV64.MultisigHashSite
import BtcLean.Impl.ISA.RV64.MultisigWalked
import BtcLean.Impl.ISA.RV64.ParseCall

/-!
  # The returns of the callees in the walk of btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * The encoding checks, the parsers and the signature hash keep the memory
    facts of the walk.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src link ptr : Word} {depth cap size : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost : Nat} {flags : Script.Flags} {script code bytes : List UInt8} {start : Memory}
  {l : List (Nat × Word)} {recs : List Word} {s : State}

/-- The stack area of the encoding checks. -/
def checkArea (sp : Word) : StackArea := ⟨sp - word 48, 0, 72⟩

/-- The state after a call that kept the facts of the walk. -/
def Resumed (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start : Memory) (keys sigs : Word) (recs : List Word)
    (src : Word) (cap : Nat) (code : List UInt8) (cost : Nat) (l : List (Nat × Word))
    (link : Word) (top spent : Nat) (m : Memory) (t : State) : Prop :=
  (t.pc = link ∧ t.regs 2 = sp ∧ t.regs 27 = c.thread) ∧
    Walked p H I sp depth c flags start keys sigs recs src cap code (cost + spent) l t.mem ∧
    GoSpent H sp [(sp + word 8, top)] spent m t.mem

/-- The frame of the encoding checks. -/
theorem check_frame (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l s.mem) :
    GoFrame p H (checkArea sp) c.thread I start s.mem := by
  have := frame.deep.1
  dsimp only at this
  exact h.paused.frame.callee (k := 48) (d := 0) (top := 72) (by dsimp only; omega)
    (by dsimp only; omega) rfl

/-- The return of an encoding check. -/
theorem checked_resumed (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l s.mem)
    (inner : FrameWords.Inner l 24 648 = true) {fault : Option Spend.DerFailure} {spent : Nat}
    {t : State}
    (done : SigParse.Checked p H (checkArea sp) c.thread link fault spent s.mem t) :
    Resumed p H I sp depth c flags start keys sigs recs src cap code cost l link 16 spent s.mem
      t := by
  have := frame.deep.1
  dsimp only at this
  have low : sp - word 48 + 48 = sp := BitVec.sub_add_cancel _ _
  refine ⟨⟨done.pc, done.stack.trans low, done.thread⟩, ?_⟩
  refine h.stepped (k := 48) (top := 16) frame done.step (by omega) (by decide) inner (by decide)
    fun i hi => ?_
  have same := done.link i hi
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at same
  change t.mem (sp - word 48 + 48 + word i) = s.mem (sp - word 48 + 48 + word i) at same
  rwa [low] at same

/-- The key check accepts every key. -/
theorem key_checked (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l s.mem)
    (inner : FrameWords.Inner l 24 648 = true)
    (pc : s.pc = btcdRV64CheckPubKeyEncodingBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : s.regs 2 = sp) (thread : s.regs 27 = c.thread)
    (engine : s.regs 10 = c.vm) (slice : s.regs 11 = ptr ∧ s.regs 12 = word size) :
    Served p lib (fun t => Resumed p H I sp depth c flags start keys sigs recs src cap code cost
      l link 16 0 s.mem t ∧ t.regs 10 = 0) s := by
  have g := check_frame frame h
  have asked : SigParse.Asked btcdRV64CheckPubKeyEncodingBase (checkArea sp) c.thread c.vm link
      ptr size s :=
    ⟨pc, back, even, stack.trans (BitVec.sub_add_cancel _ _).symm, thread, engine, slice⟩
  refine (SigParse.keyEncoding_run asked (env.world g) (env.site g) (le_refl 72)).mono
    fun t done => ⟨checked_resumed frame h inner done, done.outcome.1⟩

/-- The signature check returns nil or the error of the first broken DER rule. -/
theorem signature_checked (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l s.mem)
    (inner : FrameWords.Inner l 24 648 = true) {sig : Item} (at_ : sig.At p I start)
    (pc : s.pc = btcdRV64CheckSignatureEncodingBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : s.regs 2 = sp) (thread : s.regs 27 = c.thread)
    (engine : s.regs 10 = c.vm)
    (slice : s.regs 11 = sig.ptr ∧ s.regs 12 = word (sig.bytes.length - 1))
    (room : cost + H.charge 24 ≤ H.room start) (boxes : Boxes p lib H) :
    Served p lib (fun t => Resumed p H I sp depth c flags start keys sigs recs src cap code cost
      l link 16 (H.charge 24) s.mem t ∧
        (t.regs 10 = 0 ↔ Spend.derFault flags sig.bytes = none)) s := by
  have g := check_frame frame h
  have used := h.paused.grown.room
  have asked : SigParse.Asked btcdRV64CheckSignatureEncodingBase (checkArea sp) c.thread c.vm link
      sig.ptr (sig.bytes.length - 1) s :=
    ⟨pc, back, even, stack.trans (BitVec.sub_add_cancel _ _).symm, thread, engine, slice⟩
  refine (SigParse.signatureEncoding_run asked (env.world g) (env.site g)
    ⟨seen_input g at_.1, item_now g at_⟩ (le_refl 72) at_.2.2.1 (by omega) boxes).mono
    fun t done => ⟨checked_resumed frame h inner done, ?_⟩
  have outcome := done.outcome
  cases fault : Spend.derFault flags sig.bytes with
  | none =>
    rw [fault] at outcome
    exact ⟨fun _ => rfl, fun _ => outcome.1⟩
  | some broken =>
    rw [fault] at outcome
    refine ⟨fun zero => absurd (outcome.1.symm.trans zero) (by decide), fun no => by cases no⟩

/-- The return of a parser. -/
theorem parsed_resumed (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l s.mem)
    (inner : FrameWords.Inner l 32 648 = true) {answer : Bool} {t : State}
    (done : Ecdsa.ParseReply H V ⟨sp, c.thread, link⟩ answer s.mem t) :
    Resumed p H I sp depth c flags start keys sigs recs src cap code cost l link 24 V.fee s.mem
      t := by
  have spent : GoSpent H sp [(sp + word 8, 24)] V.fee s.mem t.mem :=
    ⟨done.grown, fun x safe off => done.kept x safe (off _ (.head _))⟩
  exact ⟨⟨done.pc, done.stack, done.thread⟩, h.call frame spent inner (by decide), spent⟩

/-- The area of a parser. -/
theorem parse_frame (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l s.mem) :
    GoFrame p H ⟨sp, V.depth, 32⟩ c.thread I start s.mem :=
  h.paused.frame.enter (d := V.depth) (top := 32)
    (by have := frame.deep.1; dsimp only at this ⊢; omega) (by dsimp only; omega)

/-- The parser says if the signature without its hash type is well formed. -/
theorem signature_parsed (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l s.mem)
    (inner : FrameWords.Inner l 32 648 = true) {sig : Item} (at_ : sig.At p I start)
    (pc : s.pc = btcdRV64ECDSASignatureParsesBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : s.regs 2 = sp) (thread : s.regs 27 = c.thread)
    (slice : s.regs 10 = sig.ptr ∧ s.regs 11 = word (sig.bytes.length - 1) ∧
      s.regs 12 = word sig.cap)
    (room : cost + V.fee ≤ H.room start) (parses : Ecdsa.Parses p lib H V) :
    Served p lib (fun t => Resumed p H I sp depth c flags start keys sigs recs src cap code cost
      l link 24 V.fee s.mem t ∧
        t.regs 10 &&& 0xff = if Spend.signatureParses sig.bytes.dropLast then 1 else 0) s := by
  have g := parse_frame frame h
  have der := drop_last at_
  have less : sig.bytes.dropLast.length = sig.bytes.length - 1 := List.length_dropLast
  have caps := at_.2.2.2
  have limit := at_.2.2.1
  have used := h.paused.grown.room
  refine (parses.signature _ _ _ (env.parse (cap := sig.cap) g
    (List.mem_of_getElem? (i := 8) rfl) pc back even stack thread
    ⟨slice.1, by rw [less]; exact slice.2.1, slice.2.2⟩ ⟨by omega, caps.2⟩ der.1
    (fun i hi => (g.same _ (der.1.2 i hi).2).trans (der.2 i hi)) (by omega) (by omega))).mono
    fun t done => ⟨parsed_resumed frame h inner done, done.bit⟩

/-- The parser says if the key is well formed. -/
theorem key_parsed (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l s.mem)
    (inner : FrameWords.Inner l 32 648 = true) {key : Item} (at_ : key.At p I start)
    (pc : s.pc = btcdRV64ECDSAPubKeyParsesBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : s.regs 2 = sp) (thread : s.regs 27 = c.thread)
    (slice : s.regs 10 = key.ptr ∧ s.regs 11 = word key.bytes.length ∧ s.regs 12 = word key.cap)
    (room : cost + V.fee ≤ H.room start) (parses : Ecdsa.Parses p lib H V) :
    Served p lib (fun t => Resumed p H I sp depth c flags start keys sigs recs src cap code cost
      l link 24 V.fee s.mem t ∧
        t.regs 10 &&& 0xff = if Spend.keyParses key.bytes then 1 else 0) s := by
  have g := parse_frame frame h
  have used := h.paused.grown.room
  refine (parses.key _ _ _ (env.parse (cap := key.cap) g (List.mem_of_getElem? (i := 7) rfl)
    pc back even stack thread slice at_.2.2.2 at_.1 (item_now g at_) at_.2.2.1 (by omega))).mono
    fun t done => ⟨parsed_resumed frame h inner done, done.bit⟩

end BtcLean.Impl.ISA.RV64.Multisig
