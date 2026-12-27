import BtcLean.Impl.ISA.RV64.Chain.TokenWalk
import BtcLean.Impl.ISA.X86.Chain.ReadToken.Done
import BtcLean.Impl.ISA.X86.Chain.TokenWalk.Places

/-!
  # A walk over a push-only script on x86-64

  The walk is the one of the RV64 proof. Only the registers of the call differ.

  Checked claims:
  * `walk_site`: the walk satisfies the conditions of the reader.
  * `walk_after`: the walk survives stores to other parts of the caller's stack.
  * `walk_step`: after a call the walk is at the next token, or the rest of the
    script has no token.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector Since TokenWalk changes_copy changes_frozen taken_part
  tokenData tokenData_length)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {H : Heap (UserData p)} {r : Nat → Word}
  {cur vec stop ptr b d v : Word} {c e : Nat} {S : Word × Nat} {sig rest data next : List UInt8}
  {m heap out : Memory} {gone : List (Word × Nat)}

/-- The walk satisfies the conditions of the reader. -/
theorem walk_site (h : TokenWalk (user p) H S cur vec stop sig m rest data ptr b c heap)
    (places : TokenPlaces p S r) (r7 : r 7 = cur) (r6 : r 6 = stop) (r1 : r 1 = vec)
    (link : Canonical (readLE heap (r 4) 8))
    (taken : H.Owned m S.1 S.2) (small : sig.length ≤ largeLimit) :
    ReadSite p H r ptr b c data rest heap := by
  obtain ⟨⟨vector, fresh, since, same⟩, cursor, text, stop, count, length⟩ := h
  subst r7 r1
  have mine := since.owned (a := S.1) (n := S.2) taken
  have away {a : Word} {k : Nat} (part : Part (a, k) S) : Apart (b, c) (a, k) :=
    (fresh.apart (a := S.1) (n := S.2) taken).mono_right part
  exact {
    link := link
    df := places.df
    top := places.top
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
    stop := r6.trans stop }

/-- The vector after a call of the reader. -/
theorem walk_held (h : TokenWalk (user p) H S cur vec stop sig m rest data ptr b c heap)
    (places : TokenPlaces p S r) (r1 : r 1 = vec)
    (read : TokenRead p H r ptr b c rest heap next d e gone v out)
    (same : Frozen (user p) heap out) :
    HeldVector (user p) H S vec m (sig.length - rest.length + next.length) next d e out := by
  obtain ⟨⟨vector, fresh, since, same0⟩, cursor, text, stop, count, length⟩ := h
  subst r1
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
    · exact .inl ⟨S, .head _, .trans (.head (by decide)) places.stackPart⟩

/-- After a call of the reader the walk is at the next token, or the script is
not a sequence of pushes. -/
theorem walk_step (h : TokenWalk (user p) H S cur vec stop sig m rest data ptr b c heap)
    (places : TokenPlaces p S r) (r7 : r 7 = cur) (r1 : r 1 = vec) (more : rest ≠ [])
    (read : TokenRead p H r ptr b c rest heap next d e gone v out)
    (same : Frozen (user p) heap out) :
    (v = 0 ∧ pushOnlyLastData sig [] = none) ∨ ∃ t tail, Scan.read rest = some (t, tail) ∧ v = 1 ∧
      readLE out (r 2) 4 = word t.opcode.toNat ∧
      if t.opcode.toNat ≤ 0x60 then
        TokenWalk (user p) H S cur vec stop sig m tail next (ptr + word t.byteSize) d e out
      else pushOnlyLastData sig [] = none := by
  have held := walk_held h places r1 read same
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
      · rw [← r7]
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

/-- The walk survives stores to other parts of the caller's stack. -/
theorem walk_after {q : Word × Nat}
    (h : TokenWalk (user p) H S cur vec stop sig m rest data ptr b c heap)
    (stores : Changes [q] heap out) (part : Part q S) (own : RV64.Span (writes p) q.1 q.2)
    (taken : H.Owned m S.1 S.2) (object : Part (vec, 24) S) (offCursor : Apart q (cur, 8))
    (offObject : Apart q (vec, 24)) :
    TokenWalk (user p) H S cur vec stop sig m rest data ptr b c out := by
  obtain ⟨held, cursor, text, stop, count, length⟩ := h
  have still := changes_frozen (p := user p) stores (by simpa using own)
  have step := Since.changes (H := H) stores
    (by simpa using taken_part (held.since.owned (a := S.1) (n := S.2) taken) part)
  have held := held.after step still taken object (by simp) (by simpa using .inl ⟨part, offObject⟩)
  have copy := changes_copy stores (a := cur) (n := 8) (by simpa using offCursor)
  exact ⟨held, by x_fact, text.frozen still, stop, count, length⟩

end BtcLean.Impl.ISA.X86.Chain
