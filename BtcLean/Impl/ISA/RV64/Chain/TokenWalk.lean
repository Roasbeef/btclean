import BtcLean.Impl.ISA.RV64.Chain.HeldVector
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Done
import BtcLean.Impl.ISA.RV64.Chain.TokenWalk.Places
import BtcLean.Script.SigOps.PayToScriptHash

/-!
  # A walk over a push-only script

  Two functions of Core look for the last push of a script. Both read one
  token after the other and keep the data of the latest one in a local vector.

  Checked claims:
  * `TokenWalk.site`: the walk satisfies the conditions of the reader.
  * `TokenWalk.step`: after a call the walk is at the next token, or the rest
    of the script has no token.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {r : Nat → Word} {cur vec stop ptr b d v : Word}
  {c e : Nat} {S : Word × Nat} {sig rest data next : List UInt8} {m heap out : Memory}
  {gone : List (Word × Nat)}

/-- The walk over `sig` has the bytes `rest` in front of it. The local vector
has the data of the latest token. -/
structure TokenWalk (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (cur vec stop : Word)
    (sig : List UInt8) (m : Memory) (rest data : List UInt8) (ptr b : Word) (c : Nat)
    (heap : Memory) : Prop where
  /-- The vector. -/
  held : HeldVector p H S vec m (sig.length - rest.length) data b c heap
  /-- The cursor. -/
  cursor : readLE heap cur 8 = ptr
  /-- The bytes in front. -/
  text : BytesAt p ptr rest heap
  /-- The end of the script. -/
  stop : stop = ptr + BitVec.ofNat 64 rest.length
  /-- The bytes in front decide the last push. -/
  count : pushOnlyLastData sig [] = pushOnlyLastData rest data
  /-- The data are a part of the script. -/
  length : data.length + rest.length ≤ sig.length

/-- The walk satisfies the conditions of the reader. -/
theorem TokenWalk.site (h : TokenWalk p H S cur vec stop sig m rest data ptr b c heap)
    (places : TokenPlaces p S r) (r10 : r 10 = cur) (r11 : r 11 = stop) (r13 : r 13 = vec)
    (taken : H.Owned m S.1 S.2) (small : sig.length ≤ largeLimit) :
    ReadSite p H r ptr b c data rest heap := by
  obtain ⟨⟨vector, fresh, since, same⟩, cursor, text, stop, count, length⟩ := h
  subst r10 r13
  have mine := since.owned (a := S.1) (n := S.2) taken
  have away {a : Word} {k : Nat} (part : Part (a, k) S) : Apart (b, c) (a, k) :=
    (fresh.apart (a := S.1) (n := S.2) taken).mono_right part
  exact {
    link := places.link
    stack := places.stack
    stackTaken := taken_part mine places.stackPart
    cursor := places.cursor
    cursorTaken := taken_part mine places.cursorPart
    opcode := places.opcode
    opcodeTaken := taken_part mine places.opcodePart
    object := places.object
    objectTaken := taken_part mine places.objectPart
    text := text
    small := by omega
    vector := vector
    offCursor := places.offCursor
    offOpcode := places.offOpcode
    offObject := places.offObject
    offBlock := (away places.stackPart).symm
    one := places.one
    two := places.two
    three := places.three
    blockCursor := away places.cursorPart
    blockOpcode := away places.opcodePart
    blockObject := away places.objectPart
    at_ := cursor
    stop := r11.trans stop }

/-- The vector after a call of the reader. -/
theorem TokenWalk.held_after (h : TokenWalk p H S cur vec stop sig m rest data ptr b c heap)
    (places : TokenPlaces p S r) (r13 : r 13 = vec)
    (read : TokenRead p H r ptr b c rest heap next d e gone v out) (same : Frozen p heap out) :
    HeldVector p H S vec m (sig.length - rest.length + next.length) next d e out := by
  obtain ⟨⟨vector, fresh, since, same0⟩, cursor, text, stop, count, length⟩ := h
  subst r13
  refine ⟨read.vector, ?_, since.trans read.step (fun g mem => ?_) fun q mem => ?_,
    same0.trans same⟩
  · rcases read.block with ⟨rfl, rfl⟩ | new
    · exact fresh
    · exact new.since since
  · obtain ⟨rfl, pos⟩ := read.gone g mem
    exact ⟨pos, fresh⟩
  · simp only [readRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨S, .head _, places.cursorPart⟩
    · exact .inl ⟨S, .head _, places.opcodePart⟩
    · exact .inl ⟨S, .head _, places.objectPart⟩
    · exact .inr fresh
    · exact .inl ⟨S, .head _, places.stackPart⟩

/-- The end of a readable string. -/
theorem BytesAt.drop (h : BytesAt p ptr rest heap) {k : Nat} (le : k ≤ rest.length) :
    BytesAt p (ptr + word k) (rest.drop k) heap := by
  obtain ⟨given, room, same⟩ := h
  have count : (rest.drop k).length = rest.length - k := List.length_drop
  refine ⟨?_, ?_, fun i lt => ?_⟩
  · rw [count]
    exact ⟨shown_slice given.shown (by omega), fun x hit => given.fixed x
      (part_slice (by omega) x hit)⟩
  · rw [count, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [count] at lt
    have := same (k + i) (by omega)
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    refine this.trans (congrArg UInt8.toBitVec ?_)
    rw [List.getElem_drop]

/-- After a call of the reader the walk is at the next token, or the script is
not a sequence of pushes. -/
theorem TokenWalk.step (h : TokenWalk p H S cur vec stop sig m rest data ptr b c heap)
    (places : TokenPlaces p S r) (r10 : r 10 = cur) (r13 : r 13 = vec) (more : rest ≠ [])
    (read : TokenRead p H r ptr b c rest heap next d e gone v out) (same : Frozen p heap out) :
    (v = 0 ∧ pushOnlyLastData sig [] = none) ∨ ∃ t tail, Scan.read rest = some (t, tail) ∧ v = 1 ∧
      readLE out (r 12) 4 = word t.opcode.toNat ∧
      if t.opcode.toNat ≤ 0x60 then
        TokenWalk p H S cur vec stop sig m tail next (ptr + word t.byteSize) d e out
      else pushOnlyLastData sig [] = none := by
  have held := h.held_after places r13 read same
  obtain ⟨_, cursor, text, stop, count, length⟩ := h
  have result := read.read
  have token := read.token
  obtain ⟨op, bytes, rfl⟩ : ∃ op bytes, rest = op :: bytes := List.exists_cons_of_ne_nil more
  rw [Core.ReadResult] at result
  cases parsed : Scan.read (op :: bytes) with
  | none =>
    rw [parsed] at result
    refine .inl ⟨result.1, ?_⟩
    rw [count, pushOnlyLastData]
    change Token.read op bytes = none at parsed
    split <;> simp_all
  | some pair =>
    obtain ⟨t, tail⟩ := pair
    rw [parsed] at result
    obtain ⟨value, opcode, at_⟩ := result
    have fits := tokenData_length parsed
    rw [← token] at fits
    have eq : next = t.data := by rw [token, tokenData, parsed]
    obtain ⟨code, _, suffix, size⟩ := Token.read_consumes (op := op) (bytes := bytes) parsed
    refine .inr ⟨t, tail, rfl, value, opcode, ?_⟩
    split
    case isTrue push =>
      have le : t.byteSize ≤ (op :: bytes).length := by omega
      refine ⟨⟨held.vector, held.fresh, held.since.less ?_, held.same⟩, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [← r10]
        exact at_
      · rw [suffix]
        exact (text.frozen same).drop le
      · rw [stop, BitVec.add_assoc, word, ← BitVec.ofNat_add, size]
      · rw [count, eq, pushOnlyLastData_of_read_some parsed (code ▸ push)]
      · omega
    case isFalse large =>
      rw [count, pushOnlyLastData]
      change Token.read op bytes = some (t, tail) at parsed
      split <;> simp_all

end BtcLean.Impl.ISA.RV64.Chain
