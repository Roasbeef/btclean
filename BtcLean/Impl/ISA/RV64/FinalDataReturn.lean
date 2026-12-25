import BtcLean.Impl.ISA.FinalToken
import BtcLean.Impl.ISA.Outcome
import BtcLean.Impl.ISA.RV64.FinalDataStep
import BtcLean.Impl.ISA.Spend.Parse

/-!
  # btcd's finalOpcodeData returns the data of the last token on RV64

  Checked claims:
  * For every script that is not empty and that parses to its end, the function
    returns the data of the last token as a slice.
  * If this data is not empty, then the slice points into the script.
  * The function writes only to its stack area, and it keeps the return address that
    its caller saved.
-/

namespace BtcLean.Impl.ISA.RV64.FinalData

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.FinalToken
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Script (Token)

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {b ra g data ptr len c : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {t : Token} {s : State}

/-- The function calls Next at the position `pos`. It keeps the slice of the token
before. The memory before the function was `m`. -/
structure AtNext (m : Memory) (b ra g data : Word) (bytes : List UInt8) (cap pos : Nat)
    (t : Token) (s : State) : Prop where
  /-- The entry of Next. -/
  pc : s.pc = btcdRV64NextBase
  /-- The registers. -/
  regs : s.regs 1 = btcdRV64FinalOpcodeDataBase + 340 ∧ s.regs 2 = b + 104 ∧ s.regs 27 = g ∧
    s.regs 10 = b + 232
  /-- The function has written only its stack area. -/
  framed : Framed m s.mem b 376
  /-- The return address, and the word at the stack pointer of the caller. -/
  saved : readLE s.mem (b + 104) 8 = ra ∧ readLE s.mem (b + 352) 8 = readLE m (b + 352) 8
  /-- The tokenizer. -/
  input : Input s.mem (b + 232) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    btcdRV64Barrier bytes pos cap
  /-- The slice of the token before. -/
  held : Slice data bytes t (readLE s.mem (b + 320) 8) (readLE s.mem (b + 128) 8)
    (readLE s.mem (b + 136) 8)

/-- The result of the function. -/
def Returned (m : Memory) (b ra g data : Word) (bytes : List UInt8) (t : Token) (s : State) :
    Prop :=
  s.pc = ra &&& ~~~1 ∧ s.regs 2 = b + 352 ∧ s.regs 27 = g ∧
  Slice data bytes t (s.regs 10) (s.regs 11) (s.regs 12) ∧ Framed m s.mem b 376 ∧
  readLE s.mem (b + 352) 8 = readLE m (b + 352) 8

/-- The memory at the call of Next: the tokenizer and the saved words are unchanged,
and the kept slice is new. -/
theorem AtNext.linked {heap : Memory} (framed : Framed m heap b 376)
    (saved : readLE heap (b + 104) 8 = ra ∧ readLE heap (b + 352) 8 = readLE m (b + 352) 8)
    (access : Access p b g data bytes)
    (input : Input heap (b + 232) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap) (held : Slice data bytes t ptr len c)
    (pc : s.pc = btcdRV64NextBase)
    (regs : s.regs 1 = btcdRV64FinalOpcodeDataBase + 340 ∧ s.regs 2 = b + 104 ∧ s.regs 27 = g ∧
      s.regs 10 = b + 232)
    (mem : s.mem = FinalData.linked heap b ptr len c) :
    AtNext m b ra g data bytes cap pos t s := by
  have area := linked_framed heap b ptr len c
  have words : readLE s.mem (b + 320) 8 = ptr ∧ readLE s.mem (b + 128) 8 = len ∧
      readLE s.mem (b + 136) 8 = c := by
    rw [mem]
    unfold FinalData.linked
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]
  refine ⟨pc, regs, ?_, ?_, ?_, ?_⟩
  · rw [mem]
    exact fun a n off => (area a n off).trans (framed a n off)
  · rw [mem]
    unfold FinalData.linked
    simp (disch := decide) only [DisjointRead.read_field, saved, and_self]
  · rw [mem]
    exact ((input.spill (access.slot 136 (by decide)) c).spill
      (access.slot 128 (by decide)) len).spill (access.slot 320 (by decide)) ptr
  · rwa [words.1, words.2.1, words.2.2]

/-- From a call of Next the function returns the last token of the script. -/
theorem loop (access : Access p b g data bytes)
    (code : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (room : (readLE m (g + 16) 8).toNat < (b + 104).toNat)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (pos : Nat) (t : Token) (s : State) (at_ : AtNext m b ra g data bytes cap pos t s)
    (valid : Spend.Parses (bytes.drop pos)) :
    CheckedArrives p s (Returned m b ra g data bytes
      ((Token.readAll (bytes.drop pos)).getLast?.getD t)) := by
  obtain ⟨pc, ⟨link, top, thread, tok⟩, framed, saved, input, held⟩ := at_
  obtain ⟨_, r, heap⟩ := s
  dsimp only at pc link top thread tok framed saved input held
  subst pc
  have codeAway := textAway access.write access.code.2
  have nextAway := textAway access.write access.next.2
  have here := framed.mapped nextAway next
  have guard : (readLE heap (g + 16) 8).toNat < (b + 104).toNat := by
    rw [framed _ _ access.safe]
    exact room
  have even : r 1 &&& ~~~1 = r 1 := by rw [link]; decide +kernel
  by_cases lt : pos < bytes.length
  · obtain ⟨token, rest, parsed, more⟩ := valid.read lt
    have push := access.push top tok thread here guard even input lt bound fits limit
    obtain ⟨_, ⟨_, rs, out⟩, path, _, ret, dest, -, rsp, g', yes, keep, -, result, slice⟩ :=
      Next.checked_readSlice push parsed
    dsimp only at dest rsp g' yes keep result slice
    rw [link] at dest
    subst dest
    have keep := kept top tok keep
    have now : Framed m out b 376 := fun a n off => (keep.framed a n off).trans (framed a n off)
    rw [tok] at result slice
    obtain ⟨progress, suffix, ready, -⟩ := result
    unfold SliceHeader at slice
    simp only [BitVec.add_assoc] at slice
    obtain ⟨u, run, pc', link', top', g₂, tok', mem⟩ :=
      again (now.mapped codeAway code) access.code access.write access.read access.aligned
        (rsp.trans top) yes slice.1 slice.2.1 slice.2.2
    have next' : AtNext m b ra g data bytes cap _ token u :=
      AtNext.linked now ⟨(keep.word 104 (by decide)).trans saved.1,
        (keep.word 352 (by decide)).trans saved.2⟩ access ready (Slice.read lt parsed fits limit)
        pc' ⟨link', top', g₂.trans (g'.trans thread), tok'⟩ mem
    obtain ⟨u', tail, done⟩ := loop access code next room bound fits limit _ token u next'
      (suffix ▸ more)
    rw [← suffix] at done
    rw [last_step lt parsed]
    exact ⟨u', ((path.tail ret).trans run).trans tail, done⟩
  · have stop := stopped_at_end input.view bound (Nat.le_of_not_lt lt)
    obtain ⟨_, ⟨_, rs, out⟩, path, _, ret, dest, -, rsp, g', no, mem⟩ :=
      Next.checked_stopped r heap (access.entry top tok thread) here (by rwa [thread, top])
        (by
          rw [top, (slots b).1]
          exact fun i hi => le_trans (by decide : 8 ≤ 376) (nextAway i hi))
        (by
          rw [top, tok, (slots b).1]
          have := (access.slot 0 (by decide)).1
          rwa [show b + word 0 = b from BitVec.add_zero b] at this)
        even (by rwa [tok])
    dsimp only at dest rsp g' no mem
    rw [link] at dest
    subst dest
    rw [top, (slots b).1] at mem
    have read (off : Word) (ap : DisjointRead (b + 0#64) 8 (b + off) 8) :
        readLE out (b + off) 8 = readLE heap (b + off) 8 := by
      rw [BitVec.add_zero] at ap
      rw [mem, store64, ap.read_store]
    have now : Framed m out b 376 := by
      rw [mem]
      intro a n off
      have : DisjointRead b 8 a n := fun i hi => le_trans (by decide : 8 ≤ 376) (off i hi)
      rw [store64, this.read_store]
      exact framed a n off
    have clear : readLE out (b + 304) 8 = 0 := by
      rw [read _ (DisjointRead.atOffsets _ (by decide))]
      have := input.clear
      rwa [BitVec.add_assoc] at this
    obtain ⟨u, run, pc', top', g₂, first, second, third, mem'⟩ :=
      finish (now.mapped codeAway code) access.code access.read access.aligned (rsp.trans top) no
        clear ((read _ (DisjointRead.atOffsets _ (by decide))).trans saved.1)
        (read _ (DisjointRead.atOffsets _ (by decide)))
        (read _ (DisjointRead.atOffsets _ (by decide)))
        (read _ (DisjointRead.atOffsets _ (by decide)))
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt lt)]
    refine ⟨u, (path.tail ret).trans run, pc', top', g₂.trans (g'.trans thread), ?_, ?_, ?_⟩
    · rw [first, second, third, Token.readAll]
      exact held
    · rwa [mem']
    · rw [mem', read _ (DisjointRead.atOffsets _ (by decide))]
      exact saved.2
termination_by bytes.length - pos

/-- For a script that is not empty and that parses to its end, finalOpcodeData
returns the data of the last token. It writes only its stack area. -/
theorem returns (access : Access p b (r 27) (r 11) bytes)
    (code : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = b + 352) (version : r 10 = 0) (size : r 12 = word bytes.length)
    (some' : bytes ≠ []) (room : (readLE m (r 27 + 16) 8).toNat < (b + 104).toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 11 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 13).toNat)
    (limit : (r 13).toNat < 2 ^ 63) (valid : Spend.Parses bytes) :
    CheckedArrives p ⟨btcdRV64FinalOpcodeDataBase, r, m⟩
      (Returned m b (r 1) (r 27) (r 11) bytes (last bytes)) := by
  have full : r 12 ≠ 0 := by
    rw [size]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact some' (List.length_eq_zero_iff.mp this)
  have space : (readLE m (r 27 + 16) 8).toNat < (b + 232).toNat := by
    have limit := access.write.1
    rw [BitVec.toNat_add] at room ⊢
    change _ < (b.toNat + 104) % 2 ^ 64 at room
    change _ < (b.toNat + 232) % 2 ^ 64
    omega
  obtain ⟨s, path, pc, link, top, g', tok, mem⟩ :=
    firstNext code access.code (textAway access.write access.code.2) access.write access.read
      access.aligned stack version full access.guard space
  have framed := initialized_framed m b r
  have input := (show Scan.Fresh (initialized m b r) (b + 232) (r 11) (word bytes.length)
      (word (r 13).toNat) from by
    rw [← size, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact receiver m b r).input framed access.tables access.flag disabled contents live
  obtain ⟨u, tail, done⟩ := loop access code next room bound fits limit 0 ⟨0, []⟩ s
    (AtNext.linked framed (links m b r) access input Slice.zero pc
      ⟨link, top, g', tok⟩ mem) valid
  exact ⟨u, path.trans tail, done⟩

end BtcLean.Impl.ISA.RV64.FinalData
