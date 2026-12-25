import BtcLean.Impl.ISA.RV64.ExecuteRebase
import BtcLean.Impl.ISA.RV64.ExecuteSwitchReady
import BtcLean.Impl.ISA.RV64.ScriptHashSaveRun

/-!
  # The start of the next script of a P2SH spend on RV64

  After Step loaded a script header, it installs a new tokenizer and returns
  to the loop. The same code runs for the locking and the redeem script.

  Checked claims:
  * Every run reaches the next call of Step with the new script at byte zero.
  * Only the frame of Step and the tokenizer change.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word} {a : StackArea}
  {old g vm pair main ra data cap index : Word} {bytes : List UInt8} {d : Nat}

/-- From a loaded script header, every run reaches Step at the first opcode of
the script. -/
theorem installRun (env : LoopEnv p live m old g vm pair main)
    (ctx : ParseInput p live m old g data cap bytes)
    (at_ : Loading a g data (word bytes.length) cap ⟨pc, r, m⟩) (base_ : a.sp = base old)
    (saved : readLE m (base old + 248) 8 = vm + 176) (calls : SavedCalls m (base old) vm ra)
    (fields : PushFields m vm index) (header : SliceAt m (vm + 288) main (word d) 1003)
    (ordinal : readLE m (vm + 160) 8 = 0) (charged : readLE m (vm + 376) 8 = 0)
    (slots : d ≤ 1003) :
    CheckedArrives p ⟨pc, r, m⟩ (fun u =>
      PushReady live m old vm main ra g data index bytes 0 cap.toNat d 0 0 u ∧
      PushControl vm m u.mem ∧ PriorSlots main d m u.mem ∧
      readLE u.mem (vm + 168) 8 = readLE m (vm + 168) 8 ∧ readLE u.mem (vm + 256) 8 = 0 ∧
      u.mem = installed (readyTemporary m (base old) data (word bytes.length) cap)
        (base old) vm ∧
      ∀ off k : Nat, off + k ≤ 440 → off + k ≤ 176 ∨ 264 ≤ off →
        readLE u.mem (vm + word off) k = readLE m (vm + word off) k) := by
  obtain ⟨loc, rsp, tg, ⟨x, y, z⟩, ptr, len, room⟩ := at_
  dsimp only at loc rsp tg x y z ptr len room
  rw [base_] at rsp
  subst loc
  have engine := env.held.engine
  have layout := ReadLayout.ofParser env.setup env.images env.parser ctx engine env.clear env.free
  have method := env.images.method
  have safe := engine.apart method.2.2.1
  have apart := layout.apart.flip
  obtain ⟨⟨pc, b, out⟩, switch, done, sp', g', mem⟩ :=
    placeLocking method.1 layout.method safe layout.methodAway
      layout.read layout.write layout.aligned engine.2.1 layout.align layout.flag
      layout.barrier env.setup.disabled apart rsp saved x y z
  dsimp only at done sp' g' mem
  rw [ptr, len, room] at mem
  subst pc
  have link : DataAccess p.readable (base old) 8 :=
    ⟨layout.aligned, by simpa using layout.read.field 0 8 (by decide)⟩
  have stack : DisjointRead vm 440 (base old) 8 := by
    simpa using apart.field 0 8 (by decide)
  have outside {b : Word} {k : Nat} (one : DisjointRead (base old + 120) 88 b k)
      (two : DisjointRead vm 440 b k) : readLE out b k = readLE m b k := by
    rw [mem]
    exact (installed_framed _ _ _ _ _ two).trans (readyTemporary_framed _ _ _ _ _ _ _ one)
  have frame := (separate env.clear).1
  have field (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (tok : ∀ j : Fin k, 88 ≤ (off + word j.val - 176).toNat) :
      readLE out (vm + off) k = readLE m (vm + off) k := by
    rw [mem]
    exact (installed_only _ _ _ _ _ (DisjointRead.atOffsets _ tok)).trans
      (readyTemporary_framed _ _ _ _ _ _ _
        (by simpa using (frame.storeField 120 88 (by decide)).field off.toNat k fits))
  have localFrame : DisjointRead (base old + 120) 88 (base old) 8 := by
    simpa using DisjointRead.atOffsets (base old) (dst := 120) (src := 0)
      (width := 88) (count := 8) (by decide)
  have linkWord : readLE out (base old) 8 = btcdRV64ExecuteLoopBase + 40 :=
    (outside localFrame stack).trans (by simpa using calls.1)
  obtain ⟨before, ⟨loc, rs, heap⟩, last, _, ret, back, stack', tg', same, more, nil, -⟩ :=
    leaveMore (switch.mapped method.1 method.2.1.2) layout.method sp' linkWord (by decide) link
  dsimp only at back stack' tg' same more nil
  subst loc heap
  have word_ (off : Word) (fits : off.toNat + 8 ≤ 296)
      (gap : ∀ i : Fin 8, 88 ≤ (off + word i.val - 120).toNat) :
      readLE out (base old + off) 8 = readLE m (base old + off) 8 :=
    outside (DisjointRead.atOffsets _ gap) (by simpa using frame.flip.field off.toNat 8 fits)
  have callers : SavedCalls out (base old) vm ra := by
    simp (disch := decide) only [SavedCalls, word_]
    exact calls
  have kept : Preserved live old 296 m out := fun b k alive away =>
    outside ((separate (env.free b k alive away)).1.storeField 120 88 (by decide))
      (engine.apart alive)
  have fresh : Scan.Fresh out (vm + 176) data (word bytes.length) (word cap.toNat) := by
    rw [mem, show word cap.toNat = cap by simp [word]]
    exact installed_fresh _ _ _ _ _ _ layout.apart.flip
  have input := fresh.input (sp := base old) (size := 296) (fun _ _ _ => rfl)
    layout.tables layout.flag (env.setup.after kept).disabled
    (fun i hi => (kept.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi))
    (env.parser.afterTables ctx.outside kept)
  obtain ⟨_, _, _, _, previous, _, err⟩ := fresh
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at previous err
  have loop := env.images.loop.after kept
  obtain ⟨u, check, start, call, top, receiver, thread, eq⟩ :=
    again loop.1 loop.2.1 layout.read layout.aligned stack' more nil callers.2.2.2.2
  refine ⟨u, (switch.trans (last.tail ret)).trans check, ?_, ?_⟩
  · refine ⟨start, call, top, receiver, thread.trans (tg'.trans (g'.trans tg)), ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    all_goals rw [eq]
    · simp (disch := decide) only [PushFields, field]
      exact fields
    · exact ⟨callers.2.1, callers.2.2.2.1, callers.2.2.2.2⟩
    · simp (disch := decide) only [SliceAt, BitVec.add_assoc, field]
      simpa only [SliceAt, BitVec.add_assoc] using header
    · exact input
    · exact previous
    · exact (field 160 8 (by decide) (by decide)).trans ordinal
    · exact (field 376 8 (by decide) (by decide)).trans charged
    · exact kept
  rw [eq]
  refine ⟨?_, ?_, field 168 8 (by decide) (by decide), err, mem, fun off k fits far =>
    field _ _ (by rw [word, BitVec.toNat_ofNat]; omega) fun j => ?_⟩
  · simp (disch := decide) only [PushControl, field]
    trivial
  · intro i hi off fits
    have low : DisjointRead (base old + 120) 88 main (24 * 1003) := by
      rw [← pushTop, BitVec.add_assoc]
      exact env.array.storeField 296 88 (by decide)
    have away := (pushStackOfReturn (r := fun _ => g) env.held env.setup ctx env.free env.clear
      env.frame env.array).away
    apply outside
    · simpa [StackPush.slot, word] using
        (low.field (24 * i) 24 (by omega)).field off.toNat 8 fits
    simpa [StackPush.slot, word] using
      (away.field (24 * i) 24 (by omega)).field off.toNat 8 fits
  have lt := j.isLt
  rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show BitVec.toNat (176 : Word) = 176 from rfl]
  omega

end BtcLean.Impl.ISA.RV64.ScriptHash
