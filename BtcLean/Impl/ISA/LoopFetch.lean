import BtcLean.Impl.ISA.LoopBetween
import BtcLean.Impl.ISA.LoopFetched
import BtcLean.Impl.ISA.LoopLower
import BtcLean.Impl.ISA.LoopReady
import BtcLean.Impl.ISA.Spend.KeyHashTokens
import BtcLean.Impl.ISA.Success
import BtcLean.Impl.ISA.TokenSliceRoom
import BtcLean.Script.Interpreter.Skip

/-!
  # From the entry of Step to the call of executeOpcode

  Step calls the tokenizer and passes the opcode and its pushed bytes to
  executeOpcode. This module does not depend on the architecture.

  Checked claims:
  * Before the end of the script the reference finds an opcode.
  * The pushed bytes of the tokenizer lie in the script.
  * After Next the memory meets the contract of executeOpcode.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (OpcodeTable.width Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Script (Token)

variable {op : UInt8} {bytes rest : List UInt8} {t : Token} {j : Job} {w : Turn} {k : Nat}
  {m mid heap : Memory} {slot table hits flag : Word}

/-- Only a data push has pushed bytes. -/
theorem read_plain (h : Token.read op bytes = some (t, rest)) (plain : op = 0 ∨ 78 < op.toNat) :
    t.data = [] := by
  rcases plain with rfl | high
  · have zero : Token.read 0 bytes = some (⟨0, []⟩, bytes) := rfl
    rw [zero] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  · rw [Script.Interpreter.Token.read_of_lt high] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
    rfl

/-- The slice of the pushed bytes, as the tokenizer keeps it. -/
def pushed (text : Word) (pos cap : Nat) (t : Token) : Item where
  ptr := sliceBase text pos cap t.opcode
  cap := (sliceCapacity pos cap t.opcode).toNat
  bytes := t.data

/-- The pushed bytes lie in the script, after the opcode and its length. -/
theorem pushed_place {text : Word} {pos cap size : Nat} {op : UInt8}
    (read : Token.read op bytes = some (t, rest)) (fits : pos + t.byteSize ≤ size)
    (most : size ≤ cap) (some : t.data ≠ []) :
    sliceBase text pos cap t.opcode = text + word (pos + 1 + Token.lengthFieldSize t.opcode) := by
  have same := (Token.read_consumes read).1
  have long : t.data.length ≠ 0 := fun e => some (List.length_eq_zero_iff.mp e)
  have wide : OpcodeTable.width t.opcode ≠ 1 := by
    intro one
    refine some (read_plain read ?_)
    rw [← same]
    by_contra! no
    have all : ∀ i : Fin 79, i.val ≠ 0 → OpcodeTable.width (UInt8.ofNat i.val) ≠ 1 := by
      decide +kernel
    refine all ⟨t.opcode.toNat, by omega⟩ (fun e => no.1 ?_) (by simpa using one)
    exact UInt8.toNat_inj.mp e
  unfold Token.byteSize at fits
  rw [sliceBase, ite_eq_right wide, payloadBase_eq (by omega)]

/-- The slice of the pushed bytes is a valid Go slice. -/
theorem pushed_room {pos cap size : Nat} {op : UInt8} (read : Token.read op bytes = some (t, rest))
    (fits : pos + t.byteSize ≤ size) (most : size ≤ cap) (limit : cap < 2 ^ 63) :
    t.data.length ≤ (sliceCapacity pos cap t.opcode).toNat ∧
      (sliceCapacity pos cap t.opcode).toNat < 2 ^ 63 := by
  by_cases kind : 1 ≤ t.opcode.toNat ∧ t.opcode.toNat ≤ 78
  · exact slice_room (.inl kind) (by omega) limit
  have none := read_plain read (by
    rw [← (Token.read_consumes read).1]
    refine (Nat.eq_zero_or_pos t.opcode.toNat).imp (fun e => UInt8.toNat_inj.mp e) fun pos => ?_
    omega)
  rw [none]
  refine ⟨Nat.zero_le _, ?_⟩
  rw [sliceCapacity]
  split
  · decide
  · rw [word, BitVec.toNat_ofNat]
    omega

/-- The next opcode, as executeOpcode gets it from Step. -/
def Turn.fetched (w : Turn) (j : Job) (k : Nat) (t : Token) : Visit :=
  w.visit k (w.pos + t.byteSize) t (pushed j.pl.text w.pos j.pl.cap t)

/-- Before the end of the script the reference finds an opcode. -/
theorem Primed.token_read (h : Primed j w m) (lt : w.pos < j.ctx.script.length) :
    ∃ t rest, Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest) ∧
      Spend.Parses rest := h.parsed.read lt

/-- A field of four bytes from its low half. -/
theorem word_four {a : Word} {n : Nat} (low : (readLE m a 4).truncate 32 = BitVec.ofNat 32 n)
    (small : n < 2 ^ 32) : readLE m a 4 = word n := by
  have wide : ((readLE m a 4).truncate 32).zeroExtend 64 = readLE m a 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp [readLE]
  rw [← wide, low]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The words of the engine that Next changes. -/
def nextWords (sp vm : Word) : List (Word × Nat) := [(sp + word 8, 8), (vm + 176, 88)]

/-- They belong to the words that Step may change. -/
theorem next_steps {sp vm : Word} {cost : Nat} {H : GoHeap}
    (h : GoSpent H sp (nextWords sp vm) cost m heap) : GoSpent H sp (stepWords sp vm) cost m heap :=
  ⟨h.grown, fun x safe away => h.kept x safe fun r mem => by
    simp only [nextWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact away _ (.head _)
    · exact away _ (by simp [stepWords])⟩

/-- A stored position as an unsigned word. -/
theorem cursor_word {a : Word} {n : Nat} (small : n < 2 ^ 31)
    (slot : signed32 (readLE m a 4) = (n : Int)) : readLE m a 4 = word n := by
  have low : (readLE m a 4).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toInt_eq
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    exact slot
  exact word_four low (by omega)

/-- After Next, and after the caller loaded its arguments, the memory meets the
contract of executeOpcode. The cursor is behind the opcode. -/
theorem Primed.fetch (h : Primed (j.under k) w m) (even : k % 8 = 0) (large : 48 ≤ k)
    (lt : w.pos < j.ctx.script.length)
    (read : Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest))
    (first : GoSpent j.H w.a.sp (nextWords w.a.sp j.pl.vm) 0 m mid)
    (done : Published m mid (j.pl.vm + 176) j.pl.text slot table hits flag j.ctx.script w.pos
      j.pl.cap t rest)
    (slice : SliceHeader mid (j.pl.vm + 176) j.pl.text w.pos j.pl.cap t)
    (second : GoSpent j.H w.a.sp [(w.a.sp + word 8, 8)] 0 mid heap) :
    Decoded j (w.fetched j k t) heap ∧
      TokenAt j.pl.vm j.pl.text j.ctx.script.length j.pl.cap (w.pos + t.byteSize) heap := by
  have spent : GoSpent j.H w.a.sp (stepWords w.a.sp j.pl.vm) 0 m heap := by
    have := (next_steps first).trans (second.wider (qs := stepWords w.a.sp j.pl.vm)
      (by simp [stepWords]) le_rfl)
    simpa using this
  obtain ⟨same, script, frame, holds⟩ := h.holds.between h.frame h.area.2 spent
  obtain ⟨op, tail, _, _⟩ := Token.read_consumes read
  have deep : j.need + k ≤ w.a.depth := h.area.1
  have top : 16 ≤ w.a.top := h.area.2
  obtain ⟨past, _, input, count, _, _, contents⟩ := done
  have cursor := Spend.tokenCursor lt read
  rw [cursor.1] at input
  have fits : w.pos + t.byteSize ≤ j.ctx.script.length := by omega
  have size : j.ctx.script.length ≤ j.pl.cap ∧ j.pl.cap < 2 ^ 63 ∧ j.ctx.script.length < 2 ^ 31 :=
    h.holds.engine.size
  have own : GoOwned j.p j.H w.a w.I (j.pl.vm + 176) 112 mid :=
    h.holds.steps.2.after first.grown
  have field (off n : Nat) (inner : off + n ≤ 112) :
      readLE heap (j.pl.vm + 176 + word off) n = readLE mid (j.pl.vm + 176 + word off) n := by
    have part := owned_part own inner
    refine second.read part.safe fun r mem i lt => ?_
    obtain rfl := List.mem_singleton.mp mem
    exact h.frame.held.off_high (part.off.2 i lt) (by omega)
  have kept : ∀ x, w.I x → heap x = mid x := fun x mem =>
    second.kept x ((h.frame.safe x mem).grown first.grown) fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact h.frame.held.off_high (h.frame.off x mem) (by omega)
  have at_ (off n : Nat) (le : off + n ≤ 32) : readLE heap (j.pl.vm + 384 + word off) n =
      readLE m (j.pl.vm + 384 + word off) n :=
    read_part (script (j.pl.vm + 384, 32) (.tail _ (.head _)))
      (h.holds.still (j.pl.vm + 384, 32) (.tail _ (.tail _ (.head _)))).read.1 le
  have place (off add : Nat) : j.pl.vm + BitVec.ofNat 64 off + word add =
      j.pl.vm + BitVec.ofNat 64 (off + add) := by
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
  have first_ : t ∈ Token.readAll (j.ctx.script.drop w.pos) := by
    rw [List.drop_eq_getElem_cons lt, Token.readAll_of_read_some read]
    exact .head _
  have at_next : readLE heap (j.pl.vm + 204) 4 = word (w.pos + t.byteSize) := by
    have := (field 28 4 (by decide)).trans (cursor_word (by omega) input.view.cursor)
    rwa [show j.pl.vm + 176 + word 28 = j.pl.vm + 204 from place 176 28] at this
  refine ⟨?_, ⟨?_, ?_, ?_, at_next, ?_⟩⟩
  rotate_left
  · have := field 0 8 (by decide)
    rw [show j.pl.vm + 176 + word 0 = j.pl.vm + 176 from place 176 0] at this
    exact this.trans input.view.basePtr
  · have := field 8 8 (by decide)
    rw [show j.pl.vm + 176 + word 8 = j.pl.vm + 176 + 8 from rfl] at this
    rw [show j.pl.vm + 184 = j.pl.vm + 176 + 8 from (place 176 8).symm]
    exact this.trans input.view.size
  · have := field 16 8 (by decide)
    rw [show j.pl.vm + 176 + word 16 = j.pl.vm + 176 + 16 from rfl] at this
    rw [show j.pl.vm + 192 = j.pl.vm + 176 + 16 from (place 176 16).symm]
    exact this.trans input.capacity
  · have := field 72 8 (by decide)
    rw [show j.pl.vm + 176 + word 72 = j.pl.vm + 176 + 72 from rfl] at this
    rw [show j.pl.vm + 248 = j.pl.vm + 176 + 72 from (place 176 72).symm]
    exact this.trans input.clear
  exact {
    frame := frame.callee (by omega) (by omega) even
    area := ⟨by change j.need ≤ w.a.depth - k; omega, rfl⟩
    holds := holds.seen (fun r mem => (holds.owned r mem).callee frame (by omega) (by omega))
      fun r mem => (holds.still r mem).callee frame (by omega) (by omega)
    data := by
      by_cases none : t.data = []
      · refine ⟨?_, fun i lt => ?_⟩
        · change Span _ _ t.data.length
          rw [none]
          exact ⟨by simpa using (BitVec.isLt _).le, fun _ no => absurd no (Nat.not_lt_zero _)⟩
        · change i < t.data.length at lt
          rw [none] at lt
          exact absurd lt (Nat.not_lt_zero _)
      have ptr := pushed_place (text := j.pl.text) read fits size.1 none
      have whole : Span (Seen j.p w.I) (sliceBase j.pl.text w.pos j.pl.cap t.opcode)
          t.data.length := by
        rw [ptr]
        refine h.holds.engine.code.1.field _ _ ?_
        change _ ≤ j.ctx.script.length
        unfold Token.byteSize at fits
        omega
      refine ⟨whole, fun i lt => ?_⟩
      have := contents i lt
      rw [slice.1] at this
      exact (kept _ (whole.2 i lt).2).trans this
    size := pushed_room read fits size.1 size.2.1
    plain := fun plain => read_plain read (op ▸ plain)
    next := ⟨at_next, fits⟩
    position := by
      refine ⟨word_four (n := w.st.opcodePosition) ?_ ?_, ?_⟩
      · have now := field 32 4 (by decide)
        have was : j.pl.vm + 176 + 32 = j.pl.vm + 208 := place 176 32
        rw [show j.pl.vm + 176 + word 32 = j.pl.vm + 208 from was] at now
        rw [was] at count
        refine (congrArg (BitVec.truncate 32) now).trans (count.trans h.position.1)
      · have := h.position.2
        have : j.ctx.script.length < 2 ^ 31 := size.2.2
        omega
      · have := h.position.2
        change w.st.opcodePosition < w.pos + t.byteSize
        omega
    nested := h.nested
    parses := h.parses
    running := by
      obtain ⟨before, eq⟩ := h.reaches
      exact ⟨t, eq ▸ List.mem_append_right _ first_, rfl⟩
    mode := (h.mode t first_).kept (by
        have := at_ 0 8 (by decide)
        rwa [show j.pl.vm + 384 + word 0 = j.pl.vm + 384 from place 384 0] at this) (by
        have := at_ 8 8 (by decide)
        rwa [show j.pl.vm + 384 + word 8 = j.pl.vm + 392 from place 384 8] at this)
    extra := j.steady _ _ _ _ h.extra fun x mem => ⟨mem, same x mem⟩
    rich := by
      have := spent.grown.room
      have left := h.enough
      have one : j.fee ≤ (j.ctx.script.length - w.pos) * j.fee :=
        Nat.le_mul_of_pos_left _ (by omega)
      change j.fee + j.hoard w.st.validationWeight w.room ≤ j.H.room heap
      change (j.ctx.script.length - w.pos) * j.fee + j.hoard w.st.validationWeight w.room +
        w.spare ≤ j.H.room m at left
      omega }

end BtcLean.Impl.ISA.Loop
