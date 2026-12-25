import BtcLean.Impl.ISA.LoopFetch
import BtcLean.Impl.ISA.Outcome
import BtcLean.Impl.ISA.Spend.Parse
import BtcLean.Impl.ISA.X86.FinalDataStep

/-!
  # btcd's finalOpcodeData returns the data of the last token on x86-64

  Checked claims:
  * For every script that is not empty and that parses to its end, the function
    returns the data of the last token as a slice.
  * If this data is not empty, then the slice points into the script.
-/

namespace BtcLean.Impl.ISA.X86.FinalData

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Script (Token)

set_option maxRecDepth 16384

/-- The last token of a script. For an empty script it is an empty token. -/
def last (bytes : List UInt8) : Token := (Token.readAll bytes).getLast?.getD ⟨0, []⟩

/-- The three words are a Go slice with the data of the token. The data lies in the
script. -/
def Slice (data : Word) (bytes : List UInt8) (t : Token) (ptr len cap : Word) : Prop :=
  len = word t.data.length ∧ t.data.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 ∧
  (t.data ≠ [] → ∃ k, ptr = data + word k ∧ k + t.data.length ≤ bytes.length ∧
    t.data = (bytes.drop k).take t.data.length)

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {b bp ra g fs data ptr len c : Word} {bytes rest : List UInt8} {pos cap : Nat} {t : Token}
  {s : State}

/-- The slice of an empty token. -/
theorem Slice.zero : Slice data bytes ⟨0, []⟩ 0 0 0 :=
  ⟨rfl, Nat.zero_le _, by decide, fun no => absurd rfl no⟩

/-- The slice that Next stores for a token. -/
theorem Slice.read (lt : pos < bytes.length)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (t, rest))
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) :
    Slice data bytes t (sliceBase data pos cap t.opcode) (word t.data.length)
      (sliceCapacity pos cap t.opcode) := by
  obtain ⟨-, consumed, -, size⟩ := Token.read_consumes parsed
  have total : pos + t.byteSize ≤ bytes.length := by
    simp only [List.length_cons, List.length_drop] at size
    omega
  obtain ⟨short, bound⟩ := Loop.pushed_room parsed total fits limit
  refine ⟨rfl, short, bound, fun some' => ?_⟩
  refine ⟨_, Loop.pushed_place parsed total fits some', ?_, ?_⟩
  · unfold Token.byteSize at total
    omega
  · rw [← List.drop_drop, (Token.read_consumes parsed).1, ← consumed, List.take_left]

/-- One token more. -/
theorem last_step (lt : pos < bytes.length)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (t, rest)) (t' : Token) :
    (Token.readAll (bytes.drop pos)).getLast?.getD t' =
      (Token.readAll rest).getLast?.getD t := by
  rw [List.drop_eq_getElem_cons lt, Token.readAll_of_read_some parsed]
  cases Token.readAll rest <;> simp [List.getLast?_cons]

/-- The function calls Next at the position `pos`. It keeps the slice of the token
before. The memory before the function was `m`. -/
structure AtNext (m : Memory) (b bp ra g fs data : Word) (bytes : List UInt8) (cap pos : Nat)
    (t : Token) (s : State) : Prop where
  /-- The entry of Next. -/
  pc : s.pc = btcdAMD64NextBase
  /-- The registers. -/
  regs : s.regs 4 = b + 40 ∧ s.regs 5 = b + 288 ∧ s.regs 14 = g ∧ s.fsBase = fs ∧
    s.regs 46 = 0 ∧ s.regs 47 = 0 ∧ s.regs 0 = b + 168
  /-- The return address of Next. -/
  link : readLE s.mem (b + 40) 8 = btcdAMD64FinalOpcodeDataBase + 402
  /-- The function has written only its stack area. -/
  framed : Framed m s.mem b 320
  /-- The saved frame pointer and the return address. -/
  saved : readLE s.mem (b + 288) 8 = bp ∧ readLE s.mem (b + 296) 8 = ra
  /-- The tokenizer. -/
  input : Input s.mem (b + 168) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    btcdAMD64Barrier bytes pos cap
  /-- The slice of the token before. -/
  held : Slice data bytes t (readLE s.mem (b + 256) 8) (readLE s.mem (b + 64) 8)
    (readLE s.mem (b + 72) 8)

/-- The result of the function. -/
def Returned (m : Memory) (b bp ra g fs data : Word) (bytes : List UInt8) (t : Token) (s : State) :
    Prop :=
  s.pc = ra ∧ s.regs 4 = b + 304 ∧ s.regs 5 = bp ∧ s.regs 14 = g ∧ s.fsBase = fs ∧
  s.regs 46 = 0 ∧ s.regs 47 = 0 ∧ Slice data bytes t (s.regs 0) (s.regs 3) (s.regs 1) ∧
  Framed m s.mem b 320

/-- The memory at the call of Next: the tokenizer and the saved words are unchanged,
and the kept slice is new. -/
theorem AtNext.linked {heap : Memory} (framed : Framed m heap b 320)
    (saved : readLE heap (b + 288) 8 = bp ∧ readLE heap (b + 296) 8 = ra)
    (access : Access p b g data bytes)
    (input : Input heap (b + 168) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap) (held : Slice data bytes t ptr len c)
    (pc : s.pc = btcdAMD64NextBase)
    (regs : s.regs 4 = b + 40 ∧ s.regs 5 = b + 288 ∧ s.regs 14 = g ∧ s.fsBase = fs ∧
      s.regs 46 = 0 ∧ s.regs 47 = 0 ∧ s.regs 0 = b + 168)
    (mem : s.mem = FinalData.linked heap b ptr len c) :
    AtNext m b bp ra g fs data bytes cap pos t s := by
  have area := linked_framed heap b ptr len c
  have words : readLE s.mem (b + 256) 8 = ptr ∧ readLE s.mem (b + 64) 8 = len ∧
      readLE s.mem (b + 72) 8 = c ∧
      readLE s.mem (b + 40) 8 = btcdAMD64FinalOpcodeDataBase + 402 := by
    rw [mem]
    unfold FinalData.linked
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]
  refine ⟨pc, regs, words.2.2.2, ?_, ?_, ?_, ?_⟩
  · rw [mem]
    exact fun a n off => (area a n off).trans (framed a n off)
  · rw [mem]
    unfold FinalData.linked
    simp (disch := decide) only [DisjointRead.read_field, saved, and_self]
  · rw [mem]
    exact (((input.spill (access.slot 72 (by decide)) c).spill
      (access.slot 64 (by decide)) len).spill
      (access.slot 256 (by decide)) ptr).spill (access.slot 40 (by decide)) _
  · rwa [words.1, words.2.1, words.2.2.1]

/-- From a call of Next the function returns the last token of the script. -/
theorem loop (access : Access p b g data bytes)
    (code : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (g + 16) 8).toNat < (b + 40).toNat) (canonical : ra.toNat < 2 ^ 47)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (pos : Nat) (t : Token) (s : State) (at_ : AtNext m b bp ra g fs data bytes cap pos t s)
    (valid : Spend.Parses (bytes.drop pos)) :
    Returns p s (Returned m b bp ra g fs data bytes
      ((Token.readAll (bytes.drop pos)).getLast?.getD t)) := by
  obtain ⟨pc, ⟨top, base, thread, seg, low, high, tok⟩, link, framed, saved, input, held⟩ := at_
  obtain ⟨_, r, f, heap, tls⟩ := s
  dsimp only at pc top base thread seg low high tok link framed saved input held
  subst pc tls
  have codeAway := textAway access.write access.code
  have nextAway := textAway access.write access.next
  have here := framed.mapped nextAway next
  have guard : (readLE heap (r 14 + 16) 8).toNat < (r 4).toNat := by
    rw [thread, top, framed _ _ access.safe]
    exact room
  by_cases lt : pos < bytes.length
  · obtain ⟨token, rest, parsed, more⟩ := valid.read lt
    have push := access.push top tok thread low high here (by rwa [← thread, ← top])
      (by rw [link]; decide) input lt bound fits limit
    obtain ⟨before, ⟨_, rs, f', out, tls⟩, path, _, ret, dest, rsp, rbp, g', fs', lo, hi, yes, keep,
      -, result, slice⟩ := Next.checked_readSlice push f fs parsed
    dsimp only at dest rsp rbp g' fs' lo hi yes keep result slice
    rw [top, link] at dest
    subst dest tls
    rw [top, BitVec.add_assoc] at rsp
    have keep := kept top tok keep
    have now : Framed m out b 320 := fun a n off => (keep.framed a n off).trans (framed a n off)
    rw [tok] at result slice
    obtain ⟨progress, suffix, ready, -⟩ := result
    unfold SliceHeader at slice
    simp only [BitVec.add_assoc] at slice
    obtain ⟨_, u, run, pc', top', base', g₂, fs₂, lo₂, hi₂, tok', mem⟩ :=
      again (f := f') (fs := fs) (now.mapped codeAway code) access.code access.write access.read
        rsp yes slice.1 slice.2.1 slice.2.2
    have next' : AtNext m b bp ra g fs data bytes cap _ token u :=
      AtNext.linked now ⟨(keep.word 288 (by decide)).trans saved.1,
        (keep.word 296 (by decide)).trans saved.2⟩ access ready (Slice.read lt parsed fits limit)
        pc' ⟨top', base'.trans (rbp.trans base), g₂.trans (g'.trans thread), fs₂,
          lo₂.trans (lo.trans low), hi₂.trans (hi.trans high), tok'⟩ mem
    have tail := loop access code next room canonical bound fits limit _ token u next'
      (suffix ▸ more)
    rw [← suffix] at tail
    rw [last_step lt parsed]
    exact Returns.prepend ((path.tail ret).trans run) tail
  · have stop := stopped_at_end input.view bound (Nat.le_of_not_lt lt)
    obtain ⟨before, ⟨_, rs, f', out, tls⟩, path, _, ret, dest, rsp, rbp, g', fs', lo, hi, no,
      mem⟩ := Next.checked_stopped r f heap fs (access.entry top tok thread) here guard
        (by
          rw [top, (slots b).1]
          exact DisjointRead.storeField nextAway 32 8 (by decide))
        (by
          rw [top, tok, (slots b).1]
          exact (access.slot 32 (by decide)).1)
        (by rw [top, link]; decide) (by rwa [tok])
    dsimp only at dest rsp rbp g' fs' lo hi no mem
    rw [top, link] at dest
    subst dest tls
    rw [top, BitVec.add_assoc] at rsp
    rw [top, (slots b).1] at mem
    have read (off : Word) (ap : DisjointRead (b + word 32) 8 (b + off) 8) :
        readLE out (b + off) 8 = readLE heap (b + off) 8 := by rw [mem, ap.read_store]
    have now : Framed m out b 320 := by
      rw [mem]
      exact Framed.write (by decide) framed
    have clear : readLE out (b + 240#64) 8 = 0 := by
      rw [read _ (DisjointRead.atOffsets _ (by decide))]
      have := input.clear
      rwa [BitVec.add_assoc] at this
    obtain ⟨last, u, run, dec, step, pc', top', base', g₂, fs₂, lo₂, hi₂, ptr, len, c, mem'⟩ :=
      finish (f := f') (fs := fs) (now.mapped codeAway code) access.code access.read rsp no clear
        ((read _ (DisjointRead.atOffsets _ (by decide))).trans saved.1)
        ((read _ (DisjointRead.atOffsets _ (by decide))).trans saved.2) canonical
        (read _ (DisjointRead.atOffsets _ (by decide)))
        (read _ (DisjointRead.atOffsets _ (by decide)))
        (read _ (DisjointRead.atOffsets _ (by decide)))
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt lt)]
    refine Returns.prepend (path.tail ret) ⟨last, u, run, dec, step, pc', top', base',
      g₂.trans (g'.trans thread), fs₂, lo₂.trans (lo.trans low), hi₂.trans (hi.trans high), ?_, ?_⟩
    · rw [ptr, len, c, Token.readAll]
      exact held
    · rwa [mem']
termination_by bytes.length - pos

/-- For a script that is not empty and that parses to its end, finalOpcodeData
returns the data of the last token. It writes only its stack area. -/
theorem returns (access : Access p b (r 14) (r 3) bytes)
    (code : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : r 4 = b + 296) (version : r 0 = 0) (size : r 1 = word bytes.length)
    (some' : bytes ≠ []) (low : r 46 = 0) (high : r 47 = 0)
    (canonical : (readLE m (b + 296) 8).toNat < 2 ^ 47)
    (room : (readLE m (r 14 + 16) 8).toNat < (b + 40).toNat)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 3 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 7).toNat)
    (limit : (r 7).toNat < 2 ^ 63) (valid : Spend.Parses bytes) :
    Returns p ⟨btcdAMD64FinalOpcodeDataBase, r, f, m, fs⟩
      (Returned m b (r 5) (readLE m (b + 296) 8) (r 14) fs (r 3) bytes (last bytes)) := by
  have full : r 1 ≠ 0 := by
    rw [size]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact some' (List.length_eq_zero_iff.mp this)
  have space : (readLE m (r 14 + 16) 8).toNat < (b + 176).toNat := by
    have limit := access.write.1
    rw [BitVec.toNat_add] at room ⊢
    change _ < (b.toNat + 40) % 2 ^ 64 at room
    change _ < (b.toNat + 176) % 2 ^ 64
    omega
  obtain ⟨_, s, path, pc, top, base, g', fs', lo, hi, tok, mem⟩ :=
    firstNext (f := f) (fs := fs) code access.code (textAway access.write access.code) access.write
      access.read low high stack version full access.guard space
  have framed := initialized_framed m b r
  have input := (show Scan.Fresh (initialized m b r) (b + 168) (r 3) (word bytes.length)
      (word (r 7).toNat) from by
    rw [← size, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact receiver m b r).input framed access.tables access.flag disabled contents live
  exact Returns.prepend path (loop access code next room canonical bound fits limit 0 ⟨0, []⟩ s
    (AtNext.linked framed (links m b r) access input Slice.zero pc
      ⟨top, base, g', fs', lo, hi, tok⟩ mem) valid)

end BtcLean.Impl.ISA.X86.FinalData
