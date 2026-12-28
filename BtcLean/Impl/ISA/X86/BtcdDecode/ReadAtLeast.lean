import BtcLean.Impl.ISA.X86.BtcdDecode.BufferRead
import BtcLean.Impl.ISA.X86.BtcdDecode.InterfaceEqual
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadLoop
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf

/-!
  # The function io.ReadAtLeast in btcd on x86-64

  Checked claims:

  * `leads_readRound`: one call of the method Read.
  * `leads_readAtLeast`: the function fills a slice from a buffer. If there are
    too few bytes, it returns an error.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now count_le count_lt)
open BtcLean.Impl.ISA.RV64.Decode (BufferAt split_apart mask_keep length_sub bytes_owned)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem leads_readRound (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {bs : List UInt8} {n cap j : Nat}
    (ready : Ready G S r m [(r 4 + 8#64, 48), (r 3, 40), (r 1, n)] [] (G.deep + 56 + 72) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40))
    (dest : Owned (reads G.p) (writes G.p) 1 (r 1, n)) (space : r 6 = BitVec.ofNat 64 cap)
    (fit : n ≤ cap) (low : cap < 2 ^ 63) (small : n < 2 ^ 32) (lt : j < n) (le : j ≤ bs.length)
    {u : Nat → Word} {heap : Memory} {g : Flags} (state : ReadLoop G S r m n bs j 0#64 u heap) :
    Leads G.p G.lib ⟨btcdAMD64ReadAtLeastBase + 186#64, u, g, heap, fs⟩ fun t =>
      t.pc = btcdAMD64ReadAtLeastBase + 186#64 ∧ t.fsBase = fs ∧
        ReadLoop G S r m n bs (min n bs.length)
          (if bs.length ≤ j then errorStringTable else 0#64) t.regs t.mem := by
  obtain ⟨now, code, mid, done, err, table, self', dest', len, space', want,
    ⟨s1, s2, s3, s4, s5, s6⟩, buffer, bytes⟩ := state
  have shown : Shown (reads G.p) 8 (0xafc9a0#64, 32) := tables.reader.shown
  have own : Within S.I (0xafc9a0#64, 32) := tables.reader.constant.own
  have method : readLE S.start 0xafc9b8#64 8 = 0x539e00#64 :=
    tables.reader.constant.read 24 8 _ (by decide)
  replace table : u 0 = 0xafc9a0#64 := table
  have dest₁ := bytes_owned dest j (n - j) (by omega)
  xgo_resume 64
  xgo_run
  rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
  xgo_run
  rw [ite_eq_left (by simp only [BitVec.toNat_ofNat]; omega)]
  xgo_run
  rw [show -(BitVec.ofNat 64 cap - BitVec.ofNat 64 j) = BitVec.ofNat 64 j - BitVec.ofNat 64 cap by
      rw [BitVec.neg_sub, BitVec.add_comm, ← BitVec.sub_eq_add_neg],
    BitVec.and_comm, mask_keep (by omega) low, length_sub (b := j) (a := n) (by omega) (by omega)]
  xgo_call leads_bufferRead (n := n - j) (bs := bs.drop j) rt gl code _ _ _ _ _ _ _ with q later got
  · exact buffer.same (by region)
  obtain ⟨buffer', count, result⟩ := got
  have gap := split_apart (r 1) (o := j) (k := n - j) (by omega)
  have kept : Same (r 1, j) heap later := by region
  xgo_run 186
  rcases Nat.eq_or_lt_of_le le with eq | more
  · rw [List.drop_eq_nil_of_le eq.ge] at buffer' count result
    simp only [List.length_nil, Nat.min_zero, ite_true, List.drop_nil] at buffer' count result
    have total : min n bs.length = j := by omega
    refine .done ⟨rfl, rfl, ?_⟩
    rw [total, ite_eq_left eq.ge]
    refine ⟨now, code, by xgo_midway, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals dsimp only
    all_goals try (simp only [↓readPut, readKnown, readMemory]; done)
    · simp only [↓readPut, List.length_nil, Nat.min_zero,
        List.drop_eq_nil_of_le eq.ge, BitVec.add_zero]
    · rwa [List.drop_eq_nil_of_le eq.ge]
    · exact bytes.same (by simp [le]) kept
  · have full : bs.drop j ≠ [] := by simpa using more
    rw [ite_eq_right full] at result
    obtain ⟨good, new⟩ := result
    rw [List.length_drop] at count
    have total : j + min (n - j) (bs.length - j) = min n bs.length := by omega
    refine .done ⟨rfl, rfl, ?_⟩
    rw [ite_eq_right (by omega)]
    refine ⟨now, code, by xgo_midway, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals dsimp only
    all_goals try (simp only [↓readPut, readKnown, readMemory]; done)
    · rw [← total, List.length_drop]
      simp only [↓readPut, BitVec.ofNat_add]
    · rwa [List.drop_drop, Nat.add_sub_cancel' lt.le, List.drop_eq_drop_min] at buffer'
    · rw [← List.take_eq_take_min]
      have parts : bs.take n = bs.take j ++ (bs.drop j).take (n - j) := by
        rw [← List.take_add, Nat.add_sub_cancel' lt.le]
      have size : (bs.take j).length = j := by simp [le]
      rw [parts]
      exact (bytes.same size kept).append (by rwa [size])

/-- The function has filled the slice at `a`, or it returns an error. -/
def FullRead (G : Program) (S : Given) (b a : Word) (n : Nat) (bs : List UInt8)
    (q : Nat → Word) (heap : Memory) : Prop :=
  if n ≤ bs.length then
    q 3 = 0#64 ∧ BufferAt G.base S heap b (bs.drop n) ∧ Symbolic.Bytes heap a (bs.take n)
  else q 3 ≠ 0#64

set_option maxRecDepth 65536 in
/-- The end of the loop with an error. -/
private theorem leads_readFailed (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {bs : List UInt8} {n j : Nat}
    (ready : Ready G S r m [(r 4 + 8#64, 48), (r 3, 40), (r 1, n)] [] (G.deep + 56 + 72) 0)
    (small : n < 2 ^ 32) (lt : j < n) (few : bs.length < n)
    {u : Nat → Word} {heap : Memory} {g : Flags}
    (state : ReadLoop G S r m n bs j errorStringTable u heap) :
    Leads G.p G.lib ⟨btcdAMD64ReadAtLeastBase + 186#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ReadAtLeastBase, r, f, m, fs⟩
        [(r 4 + 8#64, 48), (r 3, 40), (r 1, n)] 0 (FullRead G S (r 3) (r 1) n bs)) := by
  obtain ⟨now, code, mid, done, err, table, self', dest', len, space', want,
    ⟨s1, s2, s3, s4, s5, s6⟩, buffer, bytes⟩ := state
  have shown := gl.errors_shown
  have own := gl.errors_own
  have eof : readLE S.start 0xf989b0#64 8 = 0xafc4a0#64 := gl.eof
  have unexpected : readLE S.start 0xf989c0#64 8 = 0xafc4a0#64 := gl.unexpected
  replace err : u 9 = 0xafc4a0#64 := err
  xgo_resume 64
  xgo_run
  rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
  xgo_run
  rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
  xgo_run
  have value : (BitVec.ofNat 64 j).toInt = j := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases Nat.eq_zero_or_pos j with none | some
  · rw [ite_eq_left (by rw [value]; omega)]
    xgo_run
    xgo_return
    rw [FullRead, ite_eq_right (by omega)]
    simp only [↓readPut]
    decide
  · rw [ite_eq_right (by rw [value]; omega)]
    xgo_run
    xgo_call leads_interfaceEqual code tables with q later same
    xgo_run
    refine leads_branch (fun _ => ?_) (fun _ => ?_)
    all_goals
      xgo_run
      xgo_return
      rw [FullRead, ite_eq_right (by omega)]
      simp only [↓readPut]
      decide

set_option maxRecDepth 65536 in
/-- The end of the loop with enough bytes. -/
private theorem leads_readEnough {bs : List UInt8} {n : Nat} {err : Word}
    (ready : Ready G S r m [(r 4 + 8#64, 48), (r 3, 40), (r 1, n)] [] (G.deep + 56 + 72) 0)
    (enough : n ≤ bs.length) {u : Nat → Word} {heap : Memory} {g : Flags}
    (state : ReadLoop G S r m n bs n err u heap) :
    Leads G.p G.lib ⟨btcdAMD64ReadAtLeastBase + 186#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ReadAtLeastBase, r, f, m, fs⟩
        [(r 4 + 8#64, 48), (r 3, 40), (r 1, n)] 0 (FullRead G S (r 3) (r 1) n bs)) := by
  obtain ⟨now, code, mid, done, err, table, self', dest', len, space', want,
    ⟨s1, s2, s3, s4, s5, s6⟩, buffer, bytes⟩ := state
  xgo_resume 64
  xgo_run
  rw [ite_eq_left (le_refl _)]
  xgo_run
  xgo_return
  rw [FullRead, ite_eq_left enough]
  exact ⟨by simp only [↓readPut], buffer, bytes⟩

/-- The loop from its first round on. -/
private theorem leads_readStart (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {bs : List UInt8} {n cap : Nat}
    (ready : Ready G S r m [(r 4 + 8#64, 48), (r 3, 40), (r 1, n)] [] (G.deep + 56 + 72) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40))
    (dest : Owned (reads G.p) (writes G.p) 1 (r 1, n)) (space : r 6 = BitVec.ofNat 64 cap)
    (fit : n ≤ cap) (low : cap < 2 ^ 63) (small : n < 2 ^ 32) {u : Nat → Word} {heap : Memory}
    {g : Flags} (start : ReadLoop G S r m n bs 0 0#64 u heap) :
    Leads G.p G.lib ⟨btcdAMD64ReadAtLeastBase + 186#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ReadAtLeastBase, r, f, m, fs⟩
        [(r 4 + 8#64, 48), (r 3, 40), (r 1, n)] 0 (FullRead G S (r 3) (r 1) n bs)) := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · exact leads_readEnough ready (Nat.zero_le _) start
  refine (leads_readRound rt gl tables ready spill self dest space fit low small pos
    (Nat.zero_le _) start).bind fun t next => ?_
  obtain ⟨pc, u, g, heap, fs'⟩ := t
  obtain ⟨at_, same, next⟩ := next
  dsimp only at at_ same next
  subst at_ same
  rcases Nat.lt_or_ge bs.length n with few | enough
  · rw [Nat.min_eq_right few.le] at next
    rcases Nat.eq_zero_or_pos bs.length with none | some
    · rw [ite_eq_left none.le] at next
      exact leads_readFailed gl tables ready small (by omega) few next
    rw [ite_eq_right (by omega)] at next
    refine (leads_readRound rt gl tables ready spill self dest space fit low small few
      le_rfl next).bind fun t next => ?_
    obtain ⟨pc, u, g, heap, fs'⟩ := t
    obtain ⟨at_, same, next⟩ := next
    dsimp only at at_ same next
    subst at_ same
    rw [Nat.min_eq_right few.le, ite_eq_left le_rfl] at next
    exact leads_readFailed gl tables ready small few few next
  · rw [Nat.min_eq_left enough] at next
    exact leads_readEnough ready enough next

set_option maxRecDepth 65536 in
/-- The function fills a slice of `n` bytes at RCX from the buffer at RBX. -/
theorem leads_readAtLeast (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (code : Linked G.p BtcdDecodeAMD64.image m) {bs : List UInt8} {n cap : Nat}
    (ready : Ready G S r m [(r 4 + 8#64, 48), (r 3, 40), (r 1, n)] [] (G.deep + 56 + 72) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40))
    (dest : Owned (reads G.p) (writes G.p) 1 (r 1, n)) (table : r 0 = bufferReaderTable)
    (len : r 7 = BitVec.ofNat 64 n) (space : r 6 = BitVec.ofNat 64 cap)
    (want : r 8 = BitVec.ofNat 64 n) (fit : n ≤ cap) (low : cap < 2 ^ 63) (small : n < 2 ^ 32)
    (buffer : BufferAt G.base S m (r 3) bs) :
    Leads G.p G.lib ⟨btcdAMD64ReadAtLeastBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ReadAtLeastBase, r, f, m, fs⟩
        [(r 4 + 8#64, 48), (r 3, 40), (r 1, n)] 0 (FullRead G S (r 3) (r 1) n bs)) := by
  xgo_start 64
  xgo_run
  rw [ite_eq_right (lt_irrefl _)]
  xgo_run 186
  refine leads_readStart rt gl tables ready spill self dest space fit low small
    ⟨now.stores (by region), code, by xgo_midway, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals try (simp only [↓readPut, readKnown, readMemory, List.drop_zero]; done)
  · exact buffer.same (by region)
  · exact fun i lt => absurd lt (by simp)

end BtcLean.Impl.ISA.X86.BtcdDecode
