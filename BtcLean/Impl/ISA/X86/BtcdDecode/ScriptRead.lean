import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadAtLeast
import BtcLean.Impl.ISA.X86.BtcdDecode.ScriptErrors
import BtcLean.Impl.ISA.X86.BtcdDecode.ScriptOut

/-!
  # The bytes of a script in btcd on x86-64

  The function readScriptBuf has room for the script in the script buffer. It
  reads the bytes.

  Checked claims:

  * `leads_scriptRead`: the function returns the bytes, or an error if there are
    not enough.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now Pool Fresh)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt ArenaStep BufferAt climb)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

/-- The ranges that the function may write after the call of alloc. -/
abbrev readRanges (r : Nat → Word) (t : Arena) (p : Word) (n : Nat) : List (Word × Nat) :=
  [(r 4 + 18446744073709551432#64, 184), (r 4 + 8#64, 72), (r 3, 40), (r 7, 8), (r 9, 72),
    (t.array, 8 * t.room), (p, n)]

/-- The ranges that calls leave alone after the call of alloc. -/
abbrev readHeld (r : Nat → Word) (t : Arena) (p : Word) (n : Nat) : List (Word × Nat) :=
  [(r 4 + 18446744073709551432#64, 184), (r 4 + 8#64, 72), (r 3, 40), (r 7, 8), (r 9, 72),
    (t.array, 8 * t.room), (p, n), (r 4, 8)]

set_option maxRecDepth 65536 in
/-- RAX has the address of the `n` bytes. -/
theorem leads_scriptRead (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    {s t : Arena} {p : Word} {n k : Nat} {ts : List UInt8} {hs new : List (Word × Nat)}
    {u : Nat → Word} {g : Flags} {heap : Memory} (code : Linked G.p BtcdDecodeAMD64.image heap)
    (ready : Ready G S r m (scriptRanges r s) [] (G.deep + 56 + 72 + 160 + 184) (scriptCost G s))
    (now : Now G.base S ⟨r 4, scriptRanges r s, scriptCost G s, m⟩
      (r 4 + 18446744073709551432#64) (G.deep + 56 + 72 + 160) (readRanges r t p n)
      (readHeld r t p n) new k heap)
    (pool : Pool G.base S ⟨r 4, scriptRanges r s, scriptCost G s, m⟩
      (r 4 + 18446744073709551432#64) (readHeld r t p n) hs heap)
    (mid : Midway G 176 r m u heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 72))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40)) (few : n < 2 ^ 32)
    (budget : climb G.base t.size ≤ k) {cost : Nat}
    (step : ArenaStep G.base m heap (r 9) s t p n cost)
    (boxes : ∀ c, t.chunks = s.chunks ++ [c] → p = c.data ∧ (c.box, 24) ∈ hs ∧
      (c.data + BitVec.ofNat 64 n, c.size - n) ∈ hs)
    (fresh : Fresh G.base m heap [s.free] (p, n))
    (one : Away (p, n) [(r 4 + 18446744073709551432#64, 184), (r 4 + 8#64, 72), (r 3, 40),
      (r 9, 72), (t.array, 8 * t.room), (r 4, 8)])
    (two : Away (t.array, 8 * t.room) [(r 4 + 18446744073709551432#64, 184), (r 4 + 8#64, 72),
      (r 3, 40), (r 9, 72)])
    (buffer : BufferAt G.base S heap (r 3) ts)
    (u0 : u 0 = p) (u3 : u 3 = BitVec.ofNat 64 n) (u1 : u 1 = BitVec.ofNat 64 n)
    (table : readLE heap (r 4 + 8#64) 8 = bufferReaderTable)
    (slot : readLE heap (r 4 + 16#64) 8 = r 3) :
    Leads G.p G.lib ⟨btcdAMD64ReadScriptBase + 689#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ReadScriptBase, r, f, m, fs⟩ (scriptRanges r s) (scriptCost G s)
        (ScriptOut G.base S m (r 3) (r 9) s (RV64.Parse.takeBytes n ts))) := by
  have own := step.own
  unfold scriptRanges at ready
  unfold Arena.free at ready
  unfold readRanges readHeld at now
  unfold readHeld at pool
  xgo_resume 176
  xgo_run
  xgo_keep pool leads_readAtLeast (n := n) (cap := n) (bs := ts) rt gl tables code with q heap₁ got
  · exact buffer.same (by region)
  have room := now.room
  unfold scriptCost at room
  dsimp only at room
  have step' : ArenaStep G.base m heap₁ (r 9) s t p n (8 * G.fee) := by
    refine step.across (fun _ => id) (fun c more y mem x hit _ => ?_) (by region) (by region)
      (fun c more => (bytes _ (boxes c more).2.1)) (by
      change G.heap.room m + climb G.base t.size ≤
        G.heap.room heap₁ + climb G.base s.size + 8 * G.fee
      omega)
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
  have same : Same (r 4, 8) heap heap₁ := by region
  have back₁ : readLE heap₁ (r 4) 8 = readLE m (r 4) 8 :=
    (same.read Part.refl).trans back
  xgo_run
  by_cases enough : n ≤ ts.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', copied⟩ := got
    rw [ite_eq_left good]
    xgo_run
    xgo_return
    rw [RV64.Parse.takeBytes, ite_eq_left enough]
    have long : (ts.take n).length = n := by rw [List.length_take]; omega
    refine ⟨by x_fact, ?_, ?_, buffer', by simpa only [readPut] using copied, t, ?_, ?_⟩
    all_goals rw [long]
    · x_fact
    · x_fact
    · exact step'
    · exact fresh.last (now.held (p, n) (by simp))
  · rw [FullRead, ite_eq_right enough] at got
    rw [ite_eq_right got]
    xgo_run
    xgo_return
    rw [RV64.Parse.takeBytes, ite_eq_right enough]
    exact ⟨got, t, p, n, step', fresh.last (now.held (p, n) (by simp))⟩

end BtcLean.Impl.ISA.X86.BtcdDecode
