import BtcLean.Impl.ISA.RV64.Decode.OutputFields
import BtcLean.Impl.ISA.RV64.Decode.StepPool
import BtcLean.Impl.ISA.RV64.Parse.OutputLayout
import BtcLean.Impl.ISA.X86.BtcdDecode.FieldNames
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadScript
import BtcLean.Impl.ISA.X86.BtcdDecode.RecordOut
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet

/-!
  # The function readTxOutBuf of btcd on x86-64

  The function reads a value and a public key script.

  Checked claims:

  * `leads_readTxOut`: the function fills the structure with the decoded output, or
    it returns an error if the decoder in Lean refuses the bytes.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now Pool Fresh room_same)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt ArenaStep BufferAt OutputFields climb arenaLimit
  fresh_none stepRanges)
open BtcLean.Impl.ISA.X86.Go Wide
open BtcLean.Serialize

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {pool : Nat → Word}

/-- The ranges that the function writes. -/
def outputRanges (r : Nat → Word) (s : Arena) : List (Word × Nat) :=
  [(r 4 + 8#64, 64), (r 3, 40), (r 8, 8), (r 11, 72), (s.array, 8 * s.room), s.free,
    (r 6, 32)]

set_option maxRecDepth 65536 in
/-- RBX has the reader, RSI the output, R8 a scratch buffer and R11 the script
buffer. -/
theorem leads_readTxOut (rt : Runtime G) (msg : MessageLibrary G) (lib : DecodeLibrary G)
    (gl : ReadGlobals G S) (tables : DecodeTables G S) (names : FieldNames G S)
    (pools : ScriptPools G pool) (pg : PoolGlobals G S pool)
    (code : Linked G.p BtcdDecodeAMD64.image m) {s : Arena} {bs : List UInt8}
    (ready : Ready G S r m (outputRanges r s) [] (G.deep + 56 + 72 + 160 + 184 + 88)
      (scriptCost G s)) (arena : ArenaAt G.base m (r 11) s)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 64))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40))
    (dest : Owned (reads G.p) (writes G.p) 1 (r 8, 8))
    (output : Owned (reads G.p) (writes G.p) 8 (r 6, 32)) (table : r 0 = bufferReaderTable)
    (len : r 9 = 8#64) (space : r 10 = 8#64) (buffer : BufferAt G.base S m (r 3) bs)
    (small : bs.length ≤ 4000000) (most : s.used + bs.length ≤ arenaLimit) :
    Leads G.p G.lib ⟨btcdAMD64ReadTxOutBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ReadTxOutBase, r, f, m, fs⟩ (outputRanges r s) (scriptCost G s)
        (RecordOut G.base S m (r 3) (r 11) s (fun x : TxOut => x.scriptPubKey.code.val)
          (OutputFields (r 6)) (Codec.decode bs))) := by
  have script := @leads_readScript G S
  unfold scriptRanges Arena.free at script
  have flag := rt.flag
  unfold outputRanges Arena.free at ready
  xgo_start 80
  xgo_run
  xgo_call leads_readAtLeast (n := 8) (bs := bs) (cap := 8) rt gl tables code with q heap got
  · exact buffer.same (by region)
  by_cases enough : 8 ≤ bs.length
  · rw [FullRead, ite_eq_left enough] at got
    obtain ⟨good, buffer', value⟩ := got
    xgo_run
    have prior := now
    replace now := prior
    xgo_call script rt msg lib gl tables pools pg (s := s) (bs := bs.drop 8) (n := 36) code
      with q₂ heap₂ got₂
    · exact arena.same (by region) (by region)
    · exact names.output
    · exact names.output_shown
    · exact buffer'.same (by region)
    · rw [List.length_drop]
      omega
    · rw [List.length_drop]
      omega
    have was := prior.stores
      (m' := (storeLE 8 (storeLE 8 heap (r 6) (readLE heap (r 8) 8))
        (r 4 + 18446744073709551528#64) 7789872#64)) (by region)
    have slot : readLE (storeLE 8 (storeLE 8 heap (r 6) (readLE heap (r 8) 8))
        (r 4 + 18446744073709551528#64) 7789872#64) (r 4 + 32#64) 8 = r 6 := by
      x_fact
    have back : readLE (storeLE 8 (storeLE 8 heap (r 6) (readLE heap (r 8) 8))
        (r 4 + 18446744073709551528#64) 7789872#64) (r 4) 8 = readLE m (r 4) 8 := by
      x_fact
    have saved : readLE (storeLE 8 (storeLE 8 heap (r 6) (readLE heap (r 8) 8))
        (r 4 + 18446744073709551528#64) 7789872#64) (r 4 + 18446744073709551608#64) 8 = r 5 := by
      x_fact
    have stored : readLE (storeLE 8 (storeLE 8 heap (r 6) (readLE heap (r 8) 8))
        (r 4 + 18446744073709551528#64) 7789872#64) (r 6) 8 = readLE heap (r 8) 8 := by
      x_fact
    generalize (storeLE 8 (storeLE 8 heap (r 6) (readLE heap (r 8) 8))
        (r 4 + 18446744073709551528#64) 7789872#64) = heap₀ at *
    have field : readLE heap₂ (r 6) 8 = readLE heap (r 8) 8 := by x_fact
    obtain ⟨t, p, n, step, fresh, same⟩ := got₂.step
    have hold := step.hold fresh was now (ks := [(r 4 + 18446744073709551528#64, 88),
      (r 4 + 8#64, 64), (r 3, 40), (r 8, 8), (r 11, 72), (r 6, 32), (r 4, 8)])
      (by unfold Arena.free; region) (by unfold Arena.free; region)
      (by unfold Arena.free; region) (by unfold Arena.free; region) (by region) (by region)
      (by unfold Arena.free; region)
    have before := was.room
    have paid := step.room
    have live := was.live
    dsimp only at before live
    clear prior was
    replace now := (now.credit (k' := climb G.base t.size) (by
      change G.heap.room m + climb G.base t.size ≤ G.heap.room heap₂ + scriptCost G s
      change G.heap.room m + _ ≤ G.heap.room heap₀ + _ at before
      change G.heap.room heap₀ + climb G.base t.size ≤
        G.heap.room heap₂ + climb G.base s.size + 8 * G.fee at paid
      unfold scriptCost at before ⊢
      omega)).less (w' := [(r 4 + 18446744073709551528#64, 88), (r 4 + 8#64, 64), (r 3, 40),
        (r 8, 8), (r 11, 72), (r 6, 32)])
        (l' := [(r 4 + 18446744073709551528#64, 88), (r 4 + 8#64, 64), (r 3, 40), (r 8, 8),
        (r 11, 72), (r 6, 32), (r 4, 8)]) (n' := []) (by region) (by region)
        (by region) le_rfl le_rfl
    xgo_run
    xgo_meet_keep hold 0x76dd56 [0, 2 ↦ r 6, 6, 7] with q₃ heap₃
    clear before
    xgo_run
    xgo_return
    obtain ⟨step', fresh'⟩ := step.finish fresh now live hold bytes
      (final := storeLE 8 heap₃ (r 6 + 8#64) (q₂ 0)) (cost' := 8 * G.fee) (by region)
      (by region) (by region) (by unfold scriptCost; dsimp only; omega)
    obtain ⟨no, yes⟩ := RV64.Parse.output_rest (bs := bs) enough value (small.trans (by decide))
    obtain found | ⟨⟨xs, rest⟩, found⟩ :=
      Option.eq_none_or_eq_some (RV64.Parse.readBytes (bs.drop 8))
    · rw [found] at got₂
      rw [no found]
      exact ⟨by simp only [readPut]; exact got₂.1, t, p, n, step', fresh'⟩
    · rw [found] at got₂
      obtain ⟨good, size, cap, buffer'', text, -⟩ := got₂
      obtain ⟨rfl, rfl⟩ := same _ _ found
      obtain ⟨x, decoded, number, script'⟩ := yes _ _ found
      rw [decoded]
      have text₃ := text.same (heap := heap₃) rfl (bytes _ (by simp [stepRanges]))
      have away := hold.away (q₂ 0, xs.length) (by simp [stepRanges])
      rw [← script'] at step' fresh' text₃ away size cap
      refine ⟨by x_fact, buffer''.same (by region), t, q₂ 0, step', fresh', ?_, ?_, ?_, ?_, ?_⟩
      · have wide : x.value.toBitVec = BitVec.ofNat 64 x.value.toNat := by simp
        rw [← wide, ← number]
        x_fact
      · x_fact
      · x_fact
      · x_fact
      · exact text₃.same rfl (by region)
  · rw [FullRead, ite_eq_right enough] at got
    xgo_run
    rw [ite_eq_right got]
    rw [RV64.Parse.output_short (by omega)]
    xgo_run
    xgo_return
    have paid := now.room
    dsimp only at paid
    unfold scriptCost at paid
    refine ⟨got, s, 0#64, 0, .none (arena.same (by region) (by region)) ?_, fresh_none _⟩
    change G.heap.room m ≤ G.heap.room heap + 8 * G.fee
    change G.heap.room m + _ ≤ G.heap.room heap + _ at paid
    omega

end BtcLean.Impl.ISA.X86.BtcdDecode
