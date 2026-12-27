import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.FetchPrevOutCopy
import BtcLean.Impl.ISA.RV64.SigHashesDouble
import BtcLean.Impl.ISA.SpentKind

/-!
  # The scan of the inputs in newTxSigHashes on RV64

  newTxSigHashes looks at each input. An outpoint of 32 zero bytes with the
  index 0xffffffff is a null outpoint. An input with a null outpoint, or whose
  spent script is not a Taproot program, needs the version 0 rules. The other
  inputs need the Taproot rules. This module follows one turn of the scan up to
  the comparison of the hash with zero.

  Checked claims:
  * An outpoint with another index goes to the test of the spent script.
  * Otherwise the function calls memequal with a copy of the hash and 32 zero
    bytes.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SigHashes (NullAt TapAt)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The words that the function keeps during the scan. -/
abbrev scanFields (link tx ptr len cap o n : Word) : Fields :=
  quad 106 (fun _ => 0) ++ [(216, 8, n), (272, 8, o), (288, 8, tx), (296, 8, ptr), (304, 8, len),
    (312, 8, cap), (0, 8, link)]

/-- The registers that the scan keeps during a turn. The flags `v1` and `v0`
are the low bytes of two registers. -/
structure ScanRegs (r : Nat → Word) (o ptr len table n v0 v1 : Word) (k : Nat) : Prop where
  /-- The place of the current input in the table. -/
  table : r 6 = table + word (8 * k)
  /-- The number of the inputs. -/
  count : r 7 = n
  /-- The number of spent outputs. -/
  len : r 8 = len
  /-- Their table. -/
  ptr : r 9 = ptr
  /-- The result. -/
  object : r 10 = o
  /-- The current input. -/
  index : r 11 = word k
  /-- An earlier input needs the version 0 rules. -/
  old : r 13 &&& 0xff = v0 &&& 0xff
  /-- An earlier input needs the Taproot rules. -/
  new : r 12 &&& 0xff = v1 &&& 0xff

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr len cap o v0 v1 table n row : Word}
  {depth cost k : Nat} {I : Word → Prop} {start : Memory} {s : State} {r q : Nat → Word}

/-- The registers of the scan do not include registers 5, 14 and 15. -/
theorem ScanRegs.kept (h : ScanRegs r o ptr len table n v0 v1 k)
    (same : ∀ i, 6 ≤ i → i ≤ 13 → q i = r i) : ScanRegs q o ptr len table n v0 v1 k where
  table := (same 6 (by decide) (by decide)).trans h.table
  count := (same 7 (by decide) (by decide)).trans h.count
  len := (same 8 (by decide) (by decide)).trans h.len
  ptr := (same 9 (by decide) (by decide)).trans h.ptr
  object := (same 10 (by decide) (by decide)).trans h.object
  index := (same 11 (by decide) (by decide)).trans h.index
  old := by rw [same 13 (by decide) (by decide)]; exact h.old
  new := by rw [same 12 (by decide) (by decide)]; exact h.new

/-- The state of the scan at the address `pc`. -/
abbrev Scanning (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o link tx ptr len cap table n : Word) (cost : Nat) (pc : Word) (k : Nat)
    (v0 v1 : Word) (s : State) : Prop :=
  Filling p H sp g depth I start o pc (scanFields link tx ptr len cap o n) [] cost s ∧
    ScanRegs s.regs o ptr len table n v0 v1 k

/-- One word of a copy to the offset `c` of the frame. -/
theorem transferTo {base pc src : Word} {code : Array (BitVec 8)} {post : State → Prop}
    {m heap : Memory} {c n i : Nat} (prior : Core.Copy.Prefix m heap src (sp + word c) n i)
    (text : Text.Mapped base code m) (safe : DisjointRead (sp + word c) n base code.size)
    (read : Span p.readable src n) (write : Span p.writable (sp + word c) n)
    (lined : src.toNat % 4 = 0 ∧ (sp + word c).toNat % 4 = 0)
    (gap : DisjointRead (sp + word c) n src n)
    (next : ∀ out, Text.Mapped base code out → Core.Copy.Prefix m out src (sp + word c) n (i + 4) →
      CheckedArrives p ⟨pc, r, out⟩ post)
    (small : n < 2 ^ 31 := by decide) (fits : i + 4 ≤ n := by decide)
    (even : i % 4 = 0 := by decide) :
    DataAccess p.readable (src + BitVec.ofNat 64 i) 4 ∧
      DataAccess p.writable (sp + BitVec.ofNat 64 (c + i)) 4 ∧
      CheckedArrives p ⟨pc, r, storeLE 4 heap (sp + BitVec.ofNat 64 (c + i))
        (BitVec.signExtend 64 (BitVec.truncate 32 (readLE heap (src + BitVec.ofNat 64 i) 4)))⟩
          post := by
  have done := FetchPrevOut.transferWord (r := r) (pc := pc) (post := post) text safe read write
    lined gap prior small fits even next
  rwa [show sp + word c + word i = sp + BitVec.ofNat 64 (c + i) by
    rw [BitVec.add_assoc]
    exact congrArg (sp + ·) (BitVec.ofNat_add _ _).symm] at done

/-- The function copies the outpoint of the next input to its frame. -/
theorem scanCopy (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 148) k v0 v1 s)
    (few : n.toNat < 2 ^ 63) (lt : k < n.toNat)
    (cell : DataAccess p.readable (table + word (8 * k)) 8 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 320⟩ g I start m → readLE m (table + word (8 * k)) 8 = row)
    (span : Span (fun x => p.readable x ∧ I x) row 36) (lined : row.toNat % 4 = 0) :
    CheckedArrives p s fun u =>
      Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 230) k v0 v1 u ∧
        ∀ j, j < 36 → u.mem (sp + word 172 + word j) = start (row + word j) := by
  obtain ⟨h, regs⟩ := h
  refine from_pc h.pc ?_
  have frame := h.seat.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by
    rw [regs.count, regs.index, decide_eq_true_iff, Int.not_le, counter few lt.le]; exact lt)]
  rv_window text ex
  simp only [regs.table, cell.2 _ frame, h.stack]
  refine ⟨cell.1, ?_⟩
  have read : Span p.readable row 36 := span.mono fun _ h => h.1
  have write : Span p.writable (sp + word 172) 36 :=
    frame.held.high frame.held.write (by dsimp only; decide)
  have safe := frame.apart code.2.1 (off := 172) (k := 36) (by dsimp only; decide)
  have gap := frame.apart (span.mono fun _ h => h.2) (off := 172) (k := 36)
    (by dsimp only; decide)
  have even : row.toNat % 4 = 0 ∧ (sp + word 172).toNat % 4 = 0 := by
    have align := frame.aligned
    refine ⟨lined, ?_⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    dsimp only at align
    omega
  have initial : Core.Copy.Prefix s.mem s.mem row (sp + word 172) 36 0 := Core.Copy.start
  have first := transferTo (r := put (put (put s.regs 14 row) 15 (sp + 172)) 5
    (BitVec.signExtend 64 (BitVec.truncate 32 (readLE s.mem row 4)))) (pc := body + 166#64)
    (post := fun u =>
      Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 230) k v0 v1 u ∧
        ∀ j < 36, u.mem (sp + (word 172 + word j)) = start (row + word j))
    initial text safe read write even gap fun mem image copied => ?_
  · simpa using first
  iterate 8
    rv_window image ex
    refine transferTo copied text safe read write even gap fun mem image copied => ?_
  have moved := Changes.framed (rs := [(sp + word 172, 36)]) copied.1 (List.mem_singleton_self _)
  have seat := h.seat.step (rs := [(172, 36)]) (more := 0)
    (frame.own (rs := GoLocals.parts _ [(172, 36)]) (l := 172) (n := 36)
      (by dsimp only; decide) ⟨_, List.mem_singleton_self _, .refl _⟩ moved)
    (of_decide_eq_true rfl) (by decide) (by change ∀ r ∈ [(172, 36)], r.1 + r.2 ≤ 320; decide)
  refine ⟨_, .refl, ⟨⟨by dsimp only; decide, h.stack, h.thread, seat⟩, regs.kept fun i lo hi => ?_⟩,
    fun j lt => ?_⟩
  · have a : i ≠ 5 := by omega
    have b : i ≠ 14 := by omega
    have c : i ≠ 15 := by omega
    simp [put_apply, a, b, c]
  refine Eq.trans ?_ ((copied.2 j lt).trans (frame.same _ (span.2 j lt).2))
  exact congrArg mem (BitVec.add_assoc _ _ _).symm

/-- Equal bytes make equal words. -/
theorem sameWord {m q : Memory} {a b : Word} {n : Nat}
    (same : ∀ i, i < n → m (a + word i) = q (b + word i)) : readLE m a n = readLE q b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have top := same n (Nat.lt_succ_self n)
    simp only [word] at top
    rw [readLE, readLE, ih fun i lt => same i (by omega), top]

/-- The index in the copy of the outpoint. -/
theorem copiedIndex {m : Memory}
    (bytes : ∀ j, j < 36 → m (sp + word 172 + word j) = start (row + word j)) :
    readLE m (sp + 204) 4 = readLE start (row + 32) 4 := by
  have at_ (a : Word) (c d : Nat) (q : Memory) (i : Nat) :
      q (a + word c + word (d + i)) = q (a + word (c + d) + word i) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, word, word, word, word, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, Nat.add_assoc]
  have byte (i : Nat) (small : i < 4) :
      m (sp + 204 + word i) = start (row + 32 + word i) := by
    have b := bytes (32 + i) (by omega)
    rw [at_ sp 172 32 m i] at b
    refine b.trans ?_
    have := at_ row 0 32 start i
    rwa [show row + word 0 = row from BitVec.add_zero _] at this
  exact sameWord byte

/-- A byte of four words in memory. -/
theorem wordsByte (m : Memory) (a : Word) (j : Nat) :
    m (a + word j) = ((words m a (j / 8)) >>> (8 * (j % 8))).truncate 8 := by
  rw [words, readLE_byte _ _ (by decide) (Nat.mod_lt _ (by decide)), BitVec.add_assoc]
  exact congrArg (fun x => m (a + x))
    ((congrArg (BitVec.ofNat 64) (Nat.div_add_mod j 8).symm).trans (BitVec.ofNat_add _ _))

/-- An outpoint with another index is not null, and the function goes to the
test of the spent script. -/
theorem scanOther (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 230) k v0 v1 s)
    (index : readLE s.mem (sp + 204) 4 ≠ 0xffffffff) :
    CheckedArrives p s fun u => Scanning p H sp g depth I start o link tx ptr len cap table n cost
      (body + 296) k v0 v1 u ∧ u.regs 5 = 0 := by
  obtain ⟨h, regs⟩ := h
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_right (by simpa using index)]
  rv_until text ex 296
  exact ⟨_, .refl, ⟨h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, regs.kept fun i lo hi =>
    by
      have a : i ≠ 5 := by omega
      have b : i ≠ 14 := by omega
      simp [put_apply, a, b]⟩, rfl⟩

/-- The current words at a place in the frame are known words. -/
theorem Filling.look {l known : Fields} {pc : Word}
    (h : Filling p H sp g depth I start o pc l known cost s) (off : Nat) (inner : off + 32 ≤ 320) :
    Filling p H sp g depth I start o pc (quad off (words s.mem (sp + word off)) ++ l) known cost
      s :=
  { h with seat := { h.seat with locals := h.seat.locals.known off inner } }

/-- The words that the function keeps during the comparison. -/
abbrev askedFields (link tx ptr len cap o table n v0 v1 : Word) (k : Nat) : Fields :=
  [(139, 1, v0 &&& 0xff), (138, 1, v1 &&& 0xff), (264, 8, table + word (8 * k)),
    (208, 8, word k)] ++ scanFields link tx ptr len cap o n

/-- For the index 0xffffffff the function compares the hash with zero. -/
theorem scanLast (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 230) k v0 v1 s)
    (index : readLE s.mem (sp + 204) 4 = 0xffffffff) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o btcdRV64MemEqualTrampolineBase
        (askedFields link tx ptr len cap o table n v0 v1 k ++
          quad 172 (words s.mem (sp + word 172))) [] cost u ∧
        u.regs 1 = body + 274 ∧ u.regs 10 = sp + word 172 ∧ u.regs 11 = sp + word 106 ∧
        u.regs 12 = word 32 := by
  obtain ⟨h, regs⟩ := h
  have hold := h.look 172 (by decide)
  generalize words s.mem (sp + word 172) = w at hold ⊢
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_left (by simpa using index)]
  rv_window text ex
  simp only [h.stack, regs.index]
  refine seatOne hold.seat code 208 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, regs.table]
  refine seatOne seat code 264 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine seatOne seat code 138 1 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => (read_low _ _ _).trans regs.new) fun m2 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine seatOne seat code 139 1 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => (read_low _ _ _).trans regs.old) fun m3 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget (fun f mem => ?_)
    fun _ h => h⟩, by change _ + _ = _; decide, rfl, rfl, rfl⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

end BtcLean.Impl.ISA.RV64.SigHashes
