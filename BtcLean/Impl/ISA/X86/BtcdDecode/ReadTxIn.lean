import BtcLean.Impl.ISA.RV64.Decode.BytesPart
import BtcLean.Impl.ISA.RV64.Decode.InputFields
import BtcLean.Impl.ISA.RV64.Decode.StepPool
import BtcLean.Impl.ISA.RV64.Parse.InputLayout
import BtcLean.Impl.ISA.X86.BtcdDecode.FieldNames
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadOutPoint
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadScript
import BtcLean.Impl.ISA.X86.BtcdDecode.RecordOut
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet

/-!
  # The function readTxInBuf of btcd on x86-64

  The function reads an outpoint, a signature script and a sequence number. It does
  not write the witness of the input.

  Checked claims:

  * `leads_readTxIn`: the function fills the structure with the decoded input, or it
    returns an error if the decoder in Lean refuses the bytes.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now Pool Fresh room_same)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt ArenaStep BufferAt InputFields climb arenaLimit
  bytes_take bytes_drop bytes_four field_word fresh_none stepRanges)
open BtcLean.Impl.ISA.X86.Go Wide
open BtcLean.Serialize

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {pool : Nat → Word}

/-- The ranges that the function writes. -/
def inputRanges (r : Nat → Word) (s : Arena) : List (Word × Nat) :=
  [(r 4 + 8#64, 64), (r 3, 40), (r 8, 8), (r 11, 72), (s.array, 8 * s.room), s.free,
    (r 6, 64), (r 6 + 88#64, 4)]

set_option maxRecDepth 65536 in
/-- RBX has the reader, RSI the input, R8 a scratch buffer and R11 the script
buffer. -/
theorem leads_readTxIn (rt : Runtime G) (msg : MessageLibrary G) (lib : DecodeLibrary G)
    (gl : ReadGlobals G S) (tables : DecodeTables G S) (names : FieldNames G S)
    (pools : ScriptPools G pool) (pg : PoolGlobals G S pool)
    (code : Linked G.p BtcdDecodeAMD64.image m) {s : Arena} {bs : List UInt8}
    (ready : Ready G S r m (inputRanges r s) [] (G.deep + 56 + 72 + 160 + 184 + 88)
      (scriptCost G s)) (arena : ArenaAt G.base m (r 11) s)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 64))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40))
    (dest : Owned (reads G.p) (writes G.p) 1 (r 8, 8))
    (input : Owned (reads G.p) (writes G.p) 8 (r 6, 96)) (table : r 0 = bufferReaderTable)
    (len : r 9 = 8#64) (space : r 10 = 8#64) (buffer : BufferAt G.base S m (r 3) bs)
    (small : bs.length ≤ 4000000) (most : s.used + bs.length ≤ arenaLimit) :
    Leads G.p G.lib ⟨btcdAMD64ReadTxInBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ReadTxInBase, r, f, m, fs⟩ (inputRanges r s) (scriptCost G s)
        (RecordOut G.base S m (r 3) (r 11) s (fun x : TxIn => x.scriptSig.code.val)
          (InputFields (r 6)) (Codec.decode bs))) := by
  have script := @leads_readScript G S
  unfold scriptRanges Arena.free at script
  have flag := rt.flag
  unfold inputRanges Arena.free at ready
  xgo_start 80
  xgo_run
  xgo_call leads_readOutPoint (bs := bs) rt gl tables code with q heap got
  · exact buffer.same (by region)
  xgo_run
  by_cases enough : 36 ≤ bs.length
  · rw [ite_eq_left enough] at got
    rw [ite_eq_left got.1]
    obtain ⟨-, buffer', point⟩ := got
    xgo_run
    have prior := now
    replace now := prior
    xgo_call script rt msg lib gl tables pools pg (s := s) (bs := bs.drop 36) (n := 34) code
      with q₂ heap₂ got₂
    · exact arena.same (by region) (by region)
    · exact names.input
    · exact names.input_shown
    · exact buffer'.same (by region)
    · rw [List.length_drop]
      omega
    · rw [List.length_drop]
      omega
    have whole : (bs.take 36).length = 36 := by rw [List.length_take]; omega
    have was := prior.stores
      (m' := storeLE 8 heap (r 4 + 18446744073709551528#64) 7789103#64) (by region)
    have point₁ := point.same
      (heap := storeLE 8 heap (r 4 + 18446744073709551528#64) 7789103#64) whole (by region)
    have slot : readLE (storeLE 8 heap (r 4 + 18446744073709551528#64) 7789103#64)
        (r 4 + 32#64) 8 = r 6 := by
      x_fact
    have back : readLE (storeLE 8 heap (r 4 + 18446744073709551528#64) 7789103#64)
        (r 4) 8 = readLE m (r 4) 8 := by
      x_fact
    have saved : readLE (storeLE 8 heap (r 4 + 18446744073709551528#64) 7789103#64)
        (r 4 + 18446744073709551608#64) 8 = r 5 := by
      x_fact
    have capacity : readLE (storeLE 8 heap (r 4 + 18446744073709551528#64) 7789103#64)
        (r 4 + 56#64) 8 = 8#64 := by
      x_fact
    have table₀ : readLE (storeLE 8 heap (r 4 + 18446744073709551528#64) 7789103#64)
        (r 4 + 8#64) 8 = bufferReaderTable := by
      x_fact
    have self₀ : readLE (storeLE 8 heap (r 4 + 18446744073709551528#64) 7789103#64)
        (r 4 + 16#64) 8 = r 3 := by
      x_fact
    have scratch : readLE (storeLE 8 heap (r 4 + 18446744073709551528#64) 7789103#64)
        (r 4 + 40#64) 8 = r 8 := by
      x_fact
    generalize (storeLE 8 heap (r 4 + 18446744073709551528#64) 7789103#64) =
      heap₀ at *
    have point₂ := point₁.same (heap := heap₂) whole (by region)
    obtain ⟨t, p, n, step, fresh, same⟩ := got₂.step
    have hold := step.hold fresh was now (ks := [(r 4 + 18446744073709551528#64, 88),
      (r 4 + 8#64, 64), (r 3, 40), (r 8, 8), (r 11, 72), (r 6, 64), (r 6 + 88#64, 4), (r 4, 8)])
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
        (r 8, 8), (r 11, 72), (r 6, 64), (r 6 + 88#64, 4)])
        (l' := [(r 4 + 18446744073709551528#64, 88), (r 4 + 8#64, 64), (r 3, 40), (r 8, 8),
        (r 11, 72), (r 6, 64), (r 6 + 88#64, 4), (r 4, 8)]) (n' := []) (by region) (by region)
        (by region) le_rfl le_rfl
    xgo_run
    xgo_meet_keep hold 0x76da55 [0, 2 ↦ r 6, 6, 7] with q₃ heap₃
    clear before
    have point₃ := point₂.same (heap := heap₃) whole (by region)
    xgo_run
    obtain found | ⟨⟨xs, rest⟩, found⟩ :=
      Option.eq_none_or_eq_some (RV64.Parse.readBytes (bs.drop 36))
    · rw [found] at got₂
      rw [ite_eq_right got₂.1]
      rw [RV64.Parse.input_none (bs := bs) (.inr (.inl found)) (small.trans (by decide))]
      xgo_run
      xgo_return
      obtain ⟨step', fresh'⟩ := step.finish fresh now live hold bytes
        (final := storeLE 8 heap₃ (r 6 + 40#64) (q₂ 0)) (cost' := 8 * G.fee) (by region)
        (by region) (by region) (by unfold scriptCost; dsimp only; omega)
      exact ⟨by simp only [readPut]; exact got₂.1, t, p, n, step', fresh'⟩
    · rw [found] at got₂
      obtain ⟨good, size, cap, buffer'', text, -⟩ := got₂
      obtain ⟨rfl, rfl⟩ := same _ _ found
      rw [ite_eq_left good]
      xgo_run
      have kept := bytes
      have own := now
      xgo_keep hold leads_readAtLeast (n := 4) (bs := rest) (cap := 8) rt gl tables code
        with q₄ heap₄ got₄
      · exact buffer''.same (by region)
      have both : ∀ q ∈ stepRanges s t (q₂ 0) xs.length, Same q heap₂ heap₄ :=
        fun q mem x hit => (bytes q mem x hit).trans (kept q mem x hit)
      xgo_run
      by_cases more : 4 ≤ rest.length
      · rw [FullRead, ite_eq_left more] at got₄
        obtain ⟨good', buffer₄, last⟩ := got₄
        rw [ite_eq_left good']
        xgo_run
        xgo_return
        obtain ⟨x, decoded, txid, script', vout, sequence⟩ :=
          RV64.Parse.input_some (bs := bs) (by omega) found more
        rw [decoded]
        have point₄ := point₃.same (heap := heap₄) whole (by region)
        have text₄ := text.same (heap := heap₄) rfl (both _ (by simp [stepRanges]))
        have away := hold.away (q₂ 0, xs.length) (by simp [stepRanges])
        obtain ⟨step', fresh'⟩ := step.finish fresh now live hold both
          (final := storeLE 4 heap₄ (r 6 + 88#64) (readLE heap₄ (r 8) 4))
          (cost' := 8 * G.fee) (by region) (by region) (by region)
          (by unfold scriptCost; dsimp only; omega)
        rw [← script'] at step' fresh' text₄ away size cap
        have end_ := point₄.same (heap := storeLE 4 heap₄ (r 6 + 88#64) (readLE heap₄ (r 8) 4))
          whole (by region)
        have index : RV64.Chain.Spells (r 6 + 32#64) ((bs.drop 32).take 4)
            (storeLE 4 heap₄ (r 6 + 88#64) (readLE heap₄ (r 8) 4)) := by
          have := bytes_drop end_ 32
          rwa [List.drop_take] at this
        refine ⟨by x_fact, buffer₄.same (by region), t, q₂ 0, step', fresh', ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
        · have := bytes_take end_ 32
          rwa [List.take_take, show min 32 36 = 32 from rfl, ← txid] at this
        · exact (vout _ _ index).trans (field_word _)
        · x_fact
        · x_fact
        · x_fact
        · exact text₄.same rfl (by region)
        · exact (sequence _ _ (bytes_four more last)).trans (field_word _)
      · rw [FullRead, ite_eq_right more] at got₄
        rw [ite_eq_right got₄]
        rw [RV64.Parse.input_none (bs := bs) (.inr (.inr ⟨xs, rest, found, by omega⟩))
          (small.trans (by decide))]
        xgo_run
        xgo_return
        obtain ⟨step', fresh'⟩ := step.finish fresh now live hold both (final := heap₄)
          (cost' := 8 * G.fee) (by region) (by region) (by region)
          (by unfold scriptCost; dsimp only; omega)
        exact ⟨by simp only [readPut]; exact got₄, _, _, _, step', fresh'⟩
  · rw [ite_eq_right enough] at got
    rw [ite_eq_right got]
    have none := RV64.Parse.input_none (bs := bs) (.inl (by omega)) (small.trans (by decide))
    rw [none]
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
