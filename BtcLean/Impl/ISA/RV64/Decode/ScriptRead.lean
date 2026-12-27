import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Decode.ReadAtLeast
import BtcLean.Impl.ISA.RV64.Decode.ScriptErrors
import BtcLean.Impl.ISA.RV64.Decode.ScriptOut

/-!
  # The bytes of a script in btcd on RV64

  The function readScriptBuf has room for the script in the script buffer. It
  reads the bytes.

  Checked claims:

  * `leads_scriptRead`: the function returns the bytes, or an error if there are
    not enough.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

/-- The ranges of the function after the call of alloc. -/
abbrev readRanges (r : Nat → Word) (t : Arena) (p : Word) (n : Nat) : List (Word × Nat) :=
  [(r 2 + 18446744073709551440#64, 176), (r 2 + 8#64, 72), (r 11, 40), (r 13, 8), (r 16, 72),
    (t.array, 8 * t.room), (p, n)]

set_option maxRecDepth 65536 in
/-- X10 has the address of the `n` bytes. -/
theorem leads_scriptRead (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {s t : Arena} {p : Word} {n k : Nat} {ts : List UInt8} {hs new : List (Word × Nat)}
    {u : Nat → Word} {heap : Memory} (code : Linked G.p BtcdDecodeRV64.image heap)
    (ready : Ready G S r m (scriptRanges r s) [] (G.deep + 48 + 64 + 152 + 176) (scriptCost G s))
    (now : Now G S ⟨r 2, scriptRanges r s, scriptCost G s, m⟩ (r 2 + 18446744073709551440#64)
      (G.deep + 48 + 64 + 152) (readRanges r t p n) (readRanges r t p n) new k heap)
    (pool : Pool G S ⟨r 2, scriptRanges r s, scriptCost G s, m⟩ (r 2 + 18446744073709551440#64)
      (readRanges r t p n) hs heap)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 72))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40)) (few : n < 2 ^ 32)
    (budget : climb G t.size ≤ k) {cost : Nat} (step : ArenaStep G m heap (r 16) s t p n cost)
    (boxes : ∀ c, t.chunks = s.chunks ++ [c] → p = c.data ∧ (c.box, 24) ∈ hs ∧
      (c.data + BitVec.ofNat 64 n, c.size - n) ∈ hs)
    (fresh : Fresh G m heap [s.free] (p, n))
    (one : Away (p, n) [(r 2 + 18446744073709551440#64, 176), (r 2 + 8#64, 72), (r 11, 40),
      (r 16, 72), (t.array, 8 * t.room)])
    (two : Away (t.array, 8 * t.room) [(r 2 + 18446744073709551440#64, 176), (r 2 + 8#64, 72),
      (r 11, 40), (r 16, 72)])
    (buffer : BufferAt G S heap (r 11) ts)
    (u2 : u 2 = r 2 + 18446744073709551440#64) (u27 : u 27 = G.thread) (u10 : u 10 = p)
    (u11 : u 11 = BitVec.ofNat 64 n) (u12 : u 12 = BitVec.ofNat 64 n)
    (back : readLE heap (r 2 + 18446744073709551440#64) 8 = r 1)
    (table : readLE heap (r 2 + 8#64) 8 = bufferReaderTable)
    (slot : readLE heap (r 2 + 16#64) 8 = r 11) :
    Leads G.p G.lib ⟨btcdRV64ReadScriptBase + 536#64, u, heap⟩
      (Returned G ⟨btcdRV64ReadScriptBase, r, m⟩ (scriptRanges r s) (scriptCost G s)
        (ScriptOut G S m (r 11) (r 16) s (Parse.takeBytes n ts))) := by
  have own := step.own
  unfold scriptRanges at ready
  unfold Arena.free at ready
  go_rest 176
  go_run
  go_keep pool leads_readAtLeast (n := n) (cap := n) (bs := ts) rt gl tables code with q heap₁ got
  · exact buffer.same (by region)
  have room := now.room
  unfold scriptCost at room
  dsimp only at room
  have step' : ArenaStep G m heap₁ (r 16) s t p n (8 * G.fee) := by
    refine step.across (fun _ => id) (fun c more y mem x hit _ => ?_) (by region) (by region)
      (fun c more => (bytes _ (boxes c more).2.1)) (by omega)
    obtain ⟨at_, box, data⟩ := boxes c more
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact (pool.held _ box x hit).live
    · by_cases low : (x - p).toNat < n
      · exact (now.held (p, n) (by simp) x low).live
      · refine (pool.held _ data x ?_).live
        rw [at_] at low
        have hit : (x - c.data).toNat < c.size := hit
        change (x - (c.data + BitVec.ofNat 64 n)).toNat < c.size - n
        bv_omega
    · exact (now.held (t.array, 8 * t.room) (by simp) x hit).live
  go_run
  by_cases enough : n ≤ ts.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', copied⟩ := got
    rw [ite_eq_left good]
    go_run
    go_return
    rw [Parse.takeBytes, ite_eq_left enough]
    have size : (ts.take n).length = n := by rw [List.length_take]; omega
    refine ⟨by rv_fact, ?_, ?_, buffer', by simpa only [readPut] using copied, t, ?_, ?_⟩
    all_goals rw [size]
    · rv_fact
    · rv_fact
    · exact step'
    · exact fresh.last (now.held (p, n) (by simp))
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    go_run
    go_return
    rw [Parse.takeBytes, ite_eq_right enough]
    exact ⟨got, t, p, n, step', fresh.last (now.held (p, n) (by simp))⟩

end BtcLean.Impl.ISA.RV64.Decode
