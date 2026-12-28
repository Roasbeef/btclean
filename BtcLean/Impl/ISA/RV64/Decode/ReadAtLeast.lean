import BtcLean.Impl.ISA.RV64.Decode.BufferRead
import BtcLean.Impl.ISA.RV64.Decode.InterfaceEqual
import BtcLean.Impl.ISA.RV64.Decode.ReadLoop

/-!
  # The function io.ReadAtLeast in btcd on RV64

  Checked claims:

  * `leads_readRound`: one call of the method Read.
  * `leads_readAtLeast`: the function fills a slice from a buffer. If there are
    too few bytes, it returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem leads_readRound (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {bs : List UInt8} {n cap j : Nat}
    (ready : Ready G S r m [(r 2 + 8#64, 48), (r 11, 40), (r 12, n)] [] (G.deep + 48 + 64) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40))
    (dest : Owned G.p.readable G.p.writable 1 (r 12, n)) (space : r 14 = BitVec.ofNat 64 cap)
    (fit : n ≤ cap) (low : cap < 2 ^ 63) (small : n < 2 ^ 32) (lt : j < n) (le : j ≤ bs.length)
    {u : Nat → Word} {heap : Memory} (state : ReadLoop G S r m n bs j 0#64 u heap) :
    Leads G.p G.lib ⟨btcdRV64ReadAtLeastBase + 160#64, u, heap⟩ fun t =>
      t.pc = btcdRV64ReadAtLeastBase + 160#64 ∧
        ReadLoop G S r m n bs (min n bs.length)
          (if bs.length ≤ j then errorStringTable else 0#64) t.regs t.mem := by
  obtain ⟨now, code, back, top, thread', done, err, table, self', dest', len, space', want,
    ⟨s1, s2, s3, s4, s5, s6⟩, buffer, bytes⟩ := state
  go_rest 64
  have shown : Shown G.p.readable 8 (0x5e7a00#64, 32) := tables.reader.shown
  have own : Within S.I (0x5e7a00#64, 32) := tables.reader.constant.own
  have method : readLE S.start 0x5e7a18#64 8 = 0x107840#64 :=
    tables.reader.constant.read 24 8 _ (by decide)
  replace table : u 10 = 0x5e7a00#64 := table
  have dest₁ := bytes_owned dest j (n - j) (by omega)
  go_run
  rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
  go_run
  rw [ite_eq_left (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [mask_keep (by omega) low, length_sub (b := j) (a := n) (by omega) (by omega),
    BitVec.add_comm _ (r 12)]
  go_call leads_bufferRead (n := n - j) (bs := bs.drop j) rt gl code _ _ _ _ _ _ _ with q later got
  · exact buffer.same (by region)
  obtain ⟨buffer', count, result⟩ := got
  have gap := split_apart (r 12) (o := j) (k := n - j) (by omega)
  have kept : Same (r 12, j) heap later := by region
  go_run 160
  rcases Nat.eq_or_lt_of_le le with eq | more
  · rw [List.drop_eq_nil_of_le eq.ge] at buffer' count result
    simp only [List.length_nil, Nat.min_zero, ite_true, List.drop_nil] at buffer' count result
    have total : min n bs.length = j := by omega
    refine .done ⟨rfl, ?_⟩
    rw [total, ite_eq_left eq.ge]
    refine ⟨now, code, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_⟩
    all_goals dsimp only
    all_goals try (rv_fact; done)
    · rw [List.drop_eq_nil_of_le eq.ge]
      simp [↓readPut]
    · rwa [List.drop_eq_nil_of_le eq.ge]
    · exact bytes.same (by simp [le]) kept
  · have full : bs.drop j ≠ [] := by simpa using more
    rw [ite_eq_right full] at result
    obtain ⟨good, new⟩ := result
    rw [List.length_drop] at count
    have total : j + min (n - j) (bs.length - j) = min n bs.length := by omega
    refine .done ⟨rfl, ?_⟩
    rw [ite_eq_right (by omega)]
    refine ⟨now, code, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_⟩
    all_goals dsimp only
    all_goals try (rv_fact; done)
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
    q 11 = 0#64 ∧ BufferAt G S heap b (bs.drop n) ∧ Symbolic.Bytes heap a (bs.take n)
  else q 11 ≠ 0#64

set_option maxRecDepth 65536 in
/-- The end of the loop with an error. -/
private theorem leads_readFailed (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {bs : List UInt8} {n j : Nat}
    (ready : Ready G S r m [(r 2 + 8#64, 48), (r 11, 40), (r 12, n)] [] (G.deep + 48 + 64) 0)
    (small : n < 2 ^ 32) (lt : j < n) (few : bs.length < n)
    {u : Nat → Word} {heap : Memory}
    (state : ReadLoop G S r m n bs j errorStringTable u heap) :
    Leads G.p G.lib ⟨btcdRV64ReadAtLeastBase + 160#64, u, heap⟩
      (Returned G ⟨btcdRV64ReadAtLeastBase, r, m⟩ [(r 2 + 8#64, 48), (r 11, 40), (r 12, n)] 0
        (FullRead G S (r 11) (r 12) n bs)) := by
  obtain ⟨now, code, back, top, thread', done, err, table, self', dest', len, space', want,
    ⟨s1, s2, s3, s4, s5, s6⟩, buffer, bytes⟩ := state
  go_rest 64
  have shown := gl.errors_shown
  have own := gl.errors_own
  have eof : readLE S.start 0xa6e970#64 8 = 0x5e74a8#64 := gl.eof
  have unexpected : readLE S.start 0xa6e980#64 8 = 0x5e74a8#64 := gl.unexpected
  replace err : u 6 = 0x5e74a8#64 := err
  go_run
  rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
  go_run
  rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
  go_run
  split_ifs with none
  · go_run
    go_return
    rw [FullRead, ite_eq_right (by omega)]
    simp only [↓readPut]
    decide
  · go_run
    go_call leads_interfaceEqual code tables with q later same
    go_run
    by_cases eq : u 7 = readLE S.start 0xa6e978#64 8
    · rw [ite_eq_left eq, ite_eq_right (by decide)]
      go_run
      go_return
      rw [FullRead, ite_eq_right (by omega)]
      simp only [↓readPut]
      decide
    · rw [ite_eq_right eq, ite_eq_left (by decide)]
      go_run
      go_return
      rw [FullRead, ite_eq_right (by omega)]
      simp only [↓readPut]
      decide

set_option maxRecDepth 65536 in
/-- The end of the loop with enough bytes. -/
private theorem leads_readEnough {bs : List UInt8} {n : Nat} {err : Word}
    (ready : Ready G S r m [(r 2 + 8#64, 48), (r 11, 40), (r 12, n)] [] (G.deep + 48 + 64) 0)
    (enough : n ≤ bs.length) {u : Nat → Word} {heap : Memory}
    (state : ReadLoop G S r m n bs n err u heap) :
    Leads G.p G.lib ⟨btcdRV64ReadAtLeastBase + 160#64, u, heap⟩
      (Returned G ⟨btcdRV64ReadAtLeastBase, r, m⟩ [(r 2 + 8#64, 48), (r 11, 40), (r 12, n)] 0
        (FullRead G S (r 11) (r 12) n bs)) := by
  obtain ⟨now, code, back, top, thread', done, err, table, self', dest', len, space', want,
    ⟨s1, s2, s3, s4, s5, s6⟩, buffer, bytes⟩ := state
  go_rest 64
  go_run
  rw [ite_eq_left (le_refl _)]
  go_run
  go_return
  rw [FullRead, ite_eq_left enough]
  exact ⟨by rv_fact, buffer, bytes⟩

/-- The loop from its first round on. -/
private theorem leads_readStart (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {bs : List UInt8} {n cap : Nat}
    (ready : Ready G S r m [(r 2 + 8#64, 48), (r 11, 40), (r 12, n)] [] (G.deep + 48 + 64) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40))
    (dest : Owned G.p.readable G.p.writable 1 (r 12, n)) (space : r 14 = BitVec.ofNat 64 cap)
    (fit : n ≤ cap) (low : cap < 2 ^ 63) (small : n < 2 ^ 32) {u : Nat → Word} {heap : Memory}
    (start : ReadLoop G S r m n bs 0 0#64 u heap) :
    Leads G.p G.lib ⟨btcdRV64ReadAtLeastBase + 160#64, u, heap⟩
      (Returned G ⟨btcdRV64ReadAtLeastBase, r, m⟩ [(r 2 + 8#64, 48), (r 11, 40), (r 12, n)] 0
        (FullRead G S (r 11) (r 12) n bs)) := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · exact leads_readEnough ready (Nat.zero_le _) start
  refine (leads_readRound rt gl tables ready spill self dest space fit low small pos
    (Nat.zero_le _) start).bind fun t next => ?_
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, next⟩ := next
  dsimp only at at_ next
  subst at_
  rcases Nat.lt_or_ge bs.length n with few | enough
  · rw [Nat.min_eq_right few.le] at next
    rcases Nat.eq_zero_or_pos bs.length with none | some
    · rw [ite_eq_left none.le] at next
      exact leads_readFailed gl tables ready small few few next
    rw [ite_eq_right (by omega)] at next
    refine (leads_readRound rt gl tables ready spill self dest space fit low small few
      le_rfl next).bind fun t next => ?_
    obtain ⟨pc, u, heap⟩ := t
    obtain ⟨at_, next⟩ := next
    dsimp only at at_ next
    subst at_
    rw [Nat.min_eq_right few.le, ite_eq_left le_rfl] at next
    exact leads_readFailed gl tables ready small few few next
  · rw [Nat.min_eq_left enough] at next
    exact leads_readEnough ready enough next

set_option maxRecDepth 65536 in
/-- The function fills a slice of `n` bytes at X12 from the buffer at X11. -/
theorem leads_readAtLeast (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (code : Linked G.p BtcdDecodeRV64.image m) {bs : List UInt8} {n cap : Nat}
    (ready : Ready G S r m [(r 2 + 8#64, 48), (r 11, 40), (r 12, n)] [] (G.deep + 48 + 64) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40))
    (dest : Owned G.p.readable G.p.writable 1 (r 12, n)) (table : r 10 = bufferReaderTable)
    (len : r 13 = BitVec.ofNat 64 n) (space : r 14 = BitVec.ofNat 64 cap)
    (want : r 15 = BitVec.ofNat 64 n) (fit : n ≤ cap) (low : cap < 2 ^ 63) (small : n < 2 ^ 32)
    (buffer : BufferAt G S m (r 11) bs) :
    Leads G.p G.lib ⟨btcdRV64ReadAtLeastBase, r, m⟩
      (Returned G ⟨btcdRV64ReadAtLeastBase, r, m⟩ [(r 2 + 8#64, 48), (r 11, 40), (r 12, n)] 0
        (FullRead G S (r 11) (r 12) n bs)) := by
  go_start 64
  go_run
  rw [ite_eq_right (lt_irrefl _)]
  go_run 160
  refine leads_readStart rt gl tables ready spill self dest space fit low small ⟨by go_state, code,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals try (rv_fact; done)
  · exact buffer.same (by region)
  · exact fun i lt => absurd lt (by simp)

end BtcLean.Impl.ISA.RV64.Decode
