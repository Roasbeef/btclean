import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Ends
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Free

/-!
  # Core's script reader with a vector for the data on RV64

  `GetScriptOp` reads one token of a script. If the caller asks for the data of
  a push, the function puts them into the caller's vector, and it may exchange
  the block of the vector for a larger one.

  Checked claims:
  * `leads_readToken`: the function returns the specified token of the rest of
    the script, or zero if there is none.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {ptr b cell d : Word} {c e : Nat} {old bytes data : List UInt8} {m mid heap : Memory}
  {gone : List (Word × Nat)}

/-- An opcode behind the pushes has no data. -/
private theorem single_data {op : UInt8} {tail : List UInt8} {t : Token} {rest : List UInt8}
    (large : 78 < op.toNat) (eq : Scan.read (op :: tail) = some (t, rest)) : t.data = [] := by
  have ne (x : UInt8) (small : x.toNat ≤ 78) : op ≠ x := by
    rintro rfl
    omega
  have zero : Token.lengthFieldSize op = 0 := by
    simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide), ne 0x4e (by decide)]
  have decoded : decodeBitVecLE (Token.lengthFieldSize op) tail = some (0, tail) := by
    rw [zero]
    rfl
  have parsed : Token.read op tail = some (⟨op, []⟩, tail) := by
    simp [Token.read, decoded, Token.directPushLength, show ¬ op.toNat ≤ 75 by omega]
  rw [Scan.read, parsed] at eq
  cases eq
  rfl

/-- The registers after the parser. -/
private theorem parsed_regs {q : Nat → Word} (regs : ReadRegs cell r u)
    (held : GetOp.HeldAt (r 13) ⟨r 2 - 112#64, r 10, r 12⟩ u q) : ReadRegs cell r q := by
  obtain ⟨u2, u8, u12, u13, u18, kept⟩ := regs
  obtain ⟨h2, h8, h12, h13, h18, h3, h4, h24, h25, h26, h27⟩ := held
  constructor <;> rv_fact

/-- The memory after the parser. -/
private theorem parsed_memory (site : ReadSite p H r ptr b c old bytes m)
    (saved : ReadSaved p lib cell r heap)
    (first : Changes [(r 12, 4), (r 13, 24), (r 2 - 4208#64, 4208)] m heap)
    (vector : ByteVector p H (r 13) [] b c heap)
    (kept : (Core.Area.mk (r 2 - 112#64) (r 10) (r 12)).Kept heap mid) :
    ReadSaved p lib cell r mid ∧ ByteVector p H (r 13) [] b c mid ∧ Frozen p m mid ∧
      Since H [] [(r 10, 8), (r 12, 4), (r 13, 24), (r 2 - 4208#64, 4208)] 0 m mid := by
  obtain ⟨link, stack, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object, objectTaken,
    text, small, vector0, offCursor, offOpcode, offObject, offBlock, one, two, three, blockCursor,
    blockOpcode, blockObject, at_, stop⟩ := site
  have guardFixed := saved.host.guardFixed
  have changes := kept_changes kept
  have same := changes_frozen (p := p) changes (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨cursor.write, opcode.write, by region⟩)
  have before := changes_frozen (p := p) first (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨opcode.write, object.write, stack.write⟩)
  have old : Since H [] [(r 10, 8), (r 12, 4), (r 13, 24), (r 2 - 4208#64, 4208)] 0 m heap :=
    (Since.changes first (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨opcodeTaken, objectTaken, stackTaken⟩)).parts fun q mem =>
        ⟨q, List.mem_cons_of_mem _ mem, .refl⟩
  have part : Part (r 2 - 112#64, 24) (r 2 - 4208#64, 4208) := by region
  have step := Since.changes (H := H) changes (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨old.owned cursorTaken, old.owned opcodeTaken,
      taken_part (old.owned stackTaken) part⟩)
  refine ⟨saved.copied (saved.host.frozen same) (saved.code.frozen same) (changes_copy changes ?_)
    (fixed_copy same guardFixed), vector.moved step (old.owned objectTaken) ?_ ?_,
    before.trans same, old.trans step (by simp) ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · exact ⟨by region, by region, by region⟩
  · exact ⟨two, three, by region⟩
  · exact ⟨blockCursor.symm, blockOpcode.symm, offBlock.mono part⟩
  · exact ⟨.inl ⟨_, .inl rfl, .refl⟩, .inl ⟨_, .inr (.inl rfl), .refl⟩,
      .inl ⟨_, .inr (.inr (.inr rfl)), part⟩⟩

/-- The bytes behind the length are a readable string. -/
private theorem payload_bytes {op : UInt8} {tail : List UInt8} {k n : Nat}
    (text : BytesAt p ptr bytes mid) (shape : bytes = op :: tail) (short : k ≤ tail.length)
    (fits : n ≤ (tail.drop k).length) :
    BytesAt p (ptr + BitVec.ofNat 64 (1 + k)) ((tail.drop k).take n) mid := by
  subst shape
  have count : ((tail.drop k).take n).length = n := by
    rw [List.length_take, Nat.min_eq_left fits]
  rw [List.length_drop] at fits
  obtain ⟨given, room, same⟩ := text
  rw [List.length_cons] at given room
  refine ⟨?_, ?_, fun i lt => ?_⟩
  · rw [count]
    exact ⟨shown_slice given.shown (by omega), fun x hit => given.fixed x
      (part_slice (by omega) x hit)⟩
  · rw [count, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [count] at lt
    have := same (1 + k + i) (by rw [List.length_cons]; omega)
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
    refine this.trans (congrArg UInt8.toBitVec ?_)
    rw [List.getElem_take, List.getElem_drop]
    simp only [show 1 + k + i = (k + i) + 1 by omega, List.getElem_cons_succ]

/-- `GetScriptOp` with a vector. The vector gets the data of the token. A new
block takes at most as many units of the room as the token has data bytes. -/
theorem leads_readToken (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (site : ReadSite p H r ptr b c old bytes m)
    (room : ∃ k, H.room m (k + bytes.length)) :
    Leads p lib ⟨coreRV64GetScriptOpBase, r, m⟩ (ReadBack p H r ptr b c bytes m) := by
  have small := site.small
  have limit : bytes.length < 2 ^ 31 := lt_of_le_of_lt small (by decide)
  refine (readStart host code site).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, regs, u11, saved, first, cur, mark, vector⟩
  dsimp only at pc regs u11 saved first cur mark vector
  subst pc
  have before := changes_frozen (p := p) first (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨site.opcode.write, site.object.write, site.stack.write⟩)
  have stack := site.stack
  have offCursor := site.offCursor
  have offOpcode := site.offOpcode
  refine (leads_parse (saved.code .getScriptOp) (by region) site.cursor site.opcode
    (site.text.frozen before) limit (by region) (by region) site.one cur mark regs.u2 regs.u8
    regs.u12 regs.u13 u11).bind ?_
  rintro ⟨pc, q, mid⟩ (⟨⟨rfl, held, kept, read⟩, why⟩ |
    ⟨_, rfl, held, op, tail, k, n, shape, less, load, fits, fields, q19, q9, q14, q20⟩)
  · obtain ⟨saved, vector, _, since⟩ := parsed_memory site saved first vector kept
    dsimp only at read why
    refine readEnd (data := []) (d := b) (e := c) (gone := []) site saved
      (parsed_regs regs held) ⟨vector, since.parts fun q mem => ?_, by simp, .inl ⟨rfl, rfl⟩,
        ?_, read⟩
    · exact ⟨q, by revert mem; simp [readRanges]; tauto, .refl⟩
    · unfold tokenData
      split
      case h_2 => rfl
      case h_1 t rest eq =>
        rcases why with null | zero | ⟨op, tail, rfl, large⟩
        · exact absurd null (site.nonnull host)
        · rw [Core.ReadResult, eq] at read
          exact absurd (read.1.symm.trans zero) (by decide)
        · exact (single_data large eq).symm
  · obtain ⟨saved, vector, same, since⟩ := parsed_memory site saved first vector fields.1
    dsimp only at held fields q19 q9 q14 q20
    have count : ((tail.drop k).take n).length = n := by
      rw [List.length_take, Nat.min_eq_left fits]
    have le : n ≤ bytes.length := by
      rw [List.length_drop] at fits
      rw [shape, List.length_cons]
      omega
    have source := payload_bytes (site.text.frozen same) shape load.2.1 fits
    have regs := parsed_regs regs held
    have next (w : Nat → Word) (out : Memory)
        (now : ReadFilled p lib H cell r b c ((tail.drop k).take n) m q w out) :
        Leads p lib ⟨coreRV64GetScriptOpBase + 182#64, w, out⟩
          (ReadBack p H r ptr b c bytes m) := by
      obtain ⟨regs, saved, w9, w19, w20, d, e, gone, vector, since, back, block⟩ := now
      rw [count] at since
      exact readFinish site saved regs shape load fits (w9.trans q9) (w19.trans q19)
        (w20.trans q20) vector since back block
    by_cases long : c < n
    · have pos : 0 < n := by omega
      have room' : ∃ k, H.room m (k + n) := by
        obtain ⟨k, all⟩ := room
        refine ⟨k, room_fewer (n := bytes.length - n) ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_cancel' le]
      obtain ⟨data, eq⟩ : ∃ data, (tail.drop k).take n = data := ⟨_, rfl⟩
      rw [eq] at count source next
      subst count
      refine ((readAsk cover site saved regs since vector fields.2.1 q9 q14 q20 long
        (le.trans small) room').frozen saved.host.keep).bind ?_
      rintro ⟨_, w, out⟩ ⟨⟨pc, d, placed, w9, w15, w11⟩, still⟩
      dsimp only at pc placed w9 w15 w11 still
      subst pc
      have start (a : Word) : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero a).symm
      obtain ⟨j, more⟩ : ∃ j, 0 + (j + 1) = data.length := ⟨data.length - 1, by omega⟩
      refine (readMove (i := 0) more placed.saved.code (source.frozen still) placed.own
        placed.wrap written_zero (by rw [← start]; exact w9) (by rw [← start]; exact w15)
        w11).bind ?_
      rintro ⟨_, v, fin⟩ ⟨pc, changes, written, fixed⟩
      dsimp only at pc changes written fixed
      subst pc
      refine (readFree cover site (placed.filled site changes fixed)
        (q20.trans ((fixed 20 (by decide)).trans placed.q20).symm) pos (le.trans small)
        written).bind ?_
      rintro ⟨_, v, fin⟩ ⟨pc, now⟩
      dsimp only at pc now
      subst pc
      exact next v fin now
    · refine (readShort site saved regs since vector fields.2.1 q9 (by rw [count]; exact q14)
        (by rw [count]; exact q20) source (by omega)).bind ?_
      rintro ⟨_, w, out⟩ ⟨pc, now⟩
      dsimp only at pc now
      subst pc
      exact next w out now

end BtcLean.Impl.ISA.RV64.Chain
