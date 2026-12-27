import BtcLean.Impl.ISA.X86.Chain.ReadParse
import BtcLean.Impl.ISA.X86.Chain.ReadToken.Free

/-!
  # Core's script reader with a vector for the data on x86-64

  `GetScriptOp` reads one token of a script. If the caller asks for the data of
  a push, the function puts them into the caller's vector, and it may exchange
  the block of the vector for a larger one.

  Checked claims:
  * `leads_readToken`: the function returns the specified token of the rest of
    the script, or zero if there is none.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (ByteVector BytesAt Since changes_copy changes_frozen payload_bytes
  room_fewer single_data taken_part tokenData)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r u : Nat → Word}
  {f : Flags} {ptr b : Word} {c : Nat} {old bytes : List UInt8} {m mid heap : Memory}

/-- Reads that agree outside the three ranges of the parser. -/
private theorem kept_changes {sp iter dst : Word} (h : (Core.Area.mk sp iter dst).Kept m heap) :
    Changes [(iter, 8), (dst, 4), (sp, 24)] m heap := by
  intro x gap
  have one (r) (mem : r ∈ [(iter, 8), (dst, 4), (sp, 24)]) : DisjointRead r.1 r.2 x 1 := by
    intro i lt
    obtain rfl : i = 0 := by omega
    simpa using gap r mem
  have eq := h x 1 ⟨one (sp, 24) (by simp), one (iter, 8) (by simp), one (dst, 4) (by simp)⟩
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The registers after the parser. -/
private theorem parsed_regs {q : Nat → Word} (df : Forward q)
    (held : GetOp.HeldAt (r 1) ⟨r 4 - 88#64, r 7, r 2⟩ q) : ReadRegs r q :=
  ⟨held.1, held.2.1, held.2.2.1, held.2.2.2, df⟩

/-- The memory after the parser. -/
private theorem parsed_memory (host : Host p lib fs) (site : ReadSite p H r ptr b c old bytes m)
    (frame : ReadFrame p fs r m heap)
    (first : Changes [(r 2, 4), (r 1, 24), (r 4 - 4200#64, 4200)] m heap)
    (vector : ByteVector (user p) H (r 1) [] b c heap)
    (kept : (Core.Area.mk (r 4 - 88#64) (r 7) (r 2)).Kept heap mid) :
    ReadFrame p fs r m mid ∧ ByteVector (user p) H (r 1) [] b c mid ∧ Frozen (user p) m mid ∧
      Since H [] [(r 7, 8), (r 2, 4), (r 1, 24), (r 4 - 4200#64, 4200)] 0 m mid := by
  obtain ⟨link, df, stack, top, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object,
    objectTaken, text, small, vector0, offCursor, offOpcode, offObject, offBlock, one, two, three,
    blockCursor, blockOpcode, blockObject, at_, stop⟩ := site
  have changes := kept_changes kept
  have part : Part (r 4 - 88#64, 24) (r 4 - 4200#64, 4200) := by region
  have more : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have same := changes_frozen (p := user p) changes (by
    simpa using ⟨cursor.write, opcode.write, by region⟩)
  have before := changes_frozen (p := user p) first (by
    simpa using ⟨opcode.write, object.write, stack.write⟩)
  have old : Since H [] [(r 7, 8), (r 2, 4), (r 1, 24), (r 4 - 4200#64, 4200)] 0 m heap :=
    (Since.changes first (by
      simpa using ⟨opcodeTaken, objectTaken, taken_part stackTaken more⟩)).parts fun q mem =>
        ⟨q, List.mem_cons_of_mem _ mem, .refl⟩
  have step := Since.changes (H := H) changes (by
    simpa using ⟨old.owned cursorTaken, old.owned opcodeTaken,
      taken_part (old.owned stackTaken) (part.trans more)⟩)
  refine ⟨frame.copied host same (changes_copy changes ?_),
    vector.moved step (old.owned objectTaken) ?_ ?_, before.trans same,
    old.trans step (by simp) ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · exact ⟨by region, by region, by region⟩
  · exact ⟨two, three, by region⟩
  · exact ⟨blockCursor.symm, blockOpcode.symm, offBlock.mono (part.trans more)⟩
  · exact ⟨.inl ⟨_, .inl rfl, .refl⟩, .inl ⟨_, .inr (.inl rfl), .refl⟩,
      .inl ⟨_, .inr (.inr (.inr rfl)), part⟩⟩

/-- `GetScriptOp` with a vector. The vector gets the data of the token. A new
block takes at most as many units of the room as the token has data bytes. -/
theorem leads_readToken (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (site : ReadSite p H r ptr b c old bytes m)
    (room : ∃ k, H.room m (k + bytes.length)) :
    Leads p lib ⟨coreAMD64GetScriptOpBase, r, f, m, fs⟩ (ReadBack p H r f fs ptr b c bytes m) := by
  have small := site.small
  have limit : bytes.length < 2 ^ 31 := lt_of_le_of_lt small (by decide)
  refine from_there (readStart host code site)
    fun u g heap ⟨regs, u0, frame, first, cur, mark, vector⟩ => ?_
  have before := changes_frozen (p := user p) first (by
    simpa using ⟨site.opcode.write, site.object.write, site.stack.write⟩)
  have stack := site.stack
  have offCursor := site.offCursor
  have offOpcode := site.offOpcode
  refine (leads_parse frame.code (by region) site.cursor site.opcode (site.text.frozen before) limit
    (by region) (by region) site.one cur mark regs.u4 regs.u5 regs.u12 regs.u3 u0 regs.df).bind ?_
  rintro ⟨pc, q, g, mid, seg⟩ ⟨⟨⟨rfl, held, tls, kept, read⟩, why⟩ |
    ⟨_, rfl, held, tls, op, tail, k, n, shape, less, load, fits, fields, q14, q13, q1, q15⟩, df⟩ <;>
    obtain rfl := tls.symm
  · obtain ⟨frame, vector, _, since⟩ := parsed_memory host site frame first vector kept
    dsimp only at read why
    refine readEnd (data := []) (d := b) (e := c) (gone := []) host site frame
      (parsed_regs df held) ⟨vector, since.parts fun q mem => ?_, by simp, .inl ⟨rfl, rfl⟩,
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
  · obtain ⟨frame, vector, same, since⟩ := parsed_memory host site frame first vector fields.1
    dsimp only at held fields q14 q13 q1 q15 df
    have count : ((tail.drop k).take n).length = n := by
      rw [List.length_take, Nat.min_eq_left fits]
    have le : n ≤ bytes.length := by
      rw [List.length_drop] at fits
      rw [shape, List.length_cons]
      omega
    have source := payload_bytes (site.text.frozen same) shape load.2.1 fits
    have regs := parsed_regs df held
    have next (w : Nat → Word) (g : Flags) (out : Memory)
        (now : ReadFilled p H fs r b c ((tail.drop k).take n) m
          (ptr + BitVec.ofNat 64 (1 + k)) q w out) :
        Leads p lib ⟨coreAMD64GetScriptOpBase + 262#64, w, g, out, fs⟩
          (ReadBack p H r f fs ptr b c bytes m) := by
      obtain ⟨regs, frame, w13, w14, w15, d, e, gone, vector, since, back, block⟩ := now
      rw [count] at since
      exact readFinish host site frame regs shape load fits w13 (w14.trans q14) (w15.trans q15)
        vector since back block
    by_cases long : c < n
    · have pos : 0 < n := by omega
      have room' : ∃ k, H.room m (k + n) := by
        obtain ⟨k, all⟩ := room
        refine ⟨k, room_fewer (n := bytes.length - n) ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_cancel' le]
      obtain ⟨data, eq⟩ : ∃ data, (tail.drop k).take n = data := ⟨_, rfl⟩
      rw [eq] at count source next
      subst count
      refine ((readAsk host cover site frame regs since vector fields.2.1 q13 q1 q15 long
        (le.trans small) room').frozen host.keep).bind ?_
      rintro ⟨_, w, g, out, seg⟩ ⟨⟨rfl, tls, d, placed, w2⟩, still⟩
      obtain rfl := tls.symm
      dsimp only at placed w2 still
      refine from_there (readMove (v := w) pos placed.frame.code (source.frozen still) placed.own
        placed.wrap ⟨w2, placed.q15, placed.q13, placed.q0, placed.regs.df, fun _ _ => rfl⟩)
        fun v g fin ⟨changes, written, now⟩ => ?_
      exact from_there (readFree host cover site (placed.filled host site changes now)
        (q15.trans now.2.1.symm) pos (le.trans small) written) next
    · exact from_there (readShort host site frame regs since vector fields.2.1 q13
        (by rw [count]; exact q1) (by rw [count]; exact q15) source (by omega)) next

end BtcLean.Impl.ISA.X86.Chain
