import BtcLean.Impl.ISA.MultisigFinalCode
import BtcLean.Impl.ISA.RV64.MultisigRemove
import BtcLean.Impl.ISA.RV64.MultisigScriptCode
import BtcLean.Impl.ISA.RV64.MultisigTrimmed

/-!
  # The final script code of btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * The opcode reaches the walk with the script code of the Script rule. A
    legacy script loses all signatures. The script of a version-zero witness
    program does not change.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Mode finalCode)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs : Word} {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e cost : Nat}
  {flags : Script.Flags} {script code : List UInt8} {start : Memory} {recs : List Word}
  {s : State}

/-- After the removal of the last signature the loop ends. -/
theorem Removing.trimmed
    (at_ : Removing p H I sp depth c flags start keys sigs recs cost c.sigs.length code s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) :
    CheckedArrives p s (fun t => ∃ src cap,
      Trimmed p H I sp depth c flags start keys sigs recs src cap code cost t) := by
  obtain ⟨pc, ⟨stack, thread, self⟩, ⟨-, idx⟩, ⟨wide, table⟩, ⟨src, cap, r5, r6, r8, coded⟩,
    paused, tables⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread self idx wide table r5 r6 r8 coded paused tables
  subst pc
  obtain ⟨u, path, pc1, sp1, g1, a5, a6, a7, a8, a10, a12, a16, mem1⟩ :=
    endRemoval (r := r) (env.seat paused.frame frame) stack idx (paused.words.get rfl) le_rfl
  exact ⟨u, path, src, cap, pc1, ⟨sp1, g1.trans thread, a10.trans self⟩,
    ⟨a7.trans wide, a12, a16.trans table⟩, ⟨a5.trans r5, a6.trans r6, a8.trans r8⟩,
    mem1 ▸ ⟨paused, tables, coded⟩⟩

/-- The opcode reaches the walk with the final script code. -/
theorem Popped.trim
    (at_ : Popped p H I sp depth c flags start keys sigs cost recs s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (all : recs.length = c.sigs.length)
    (room : cost + removalCost H (script.drop cur.sep) (c.sigs.reverse.map Item.bytes) ≤
      H.room start)
    (moves : Moves p lib) (alloc : Allocates p lib H) :
    Served p lib (fun u => ∃ src cap, Trimmed p H I sp depth c flags start keys sigs recs src cap
      (finalCode c (script.drop cur.sep))
      (cost + removalCost H (script.drop cur.sep) (c.sigs.reverse.map Item.bytes)) u) s := by
  refine .block (at_.load env frame) fun t ⟨src, cap, pc, ⟨stack, thread, self⟩, wide, slice,
    walked⟩ => ?_
  obtain ⟨_, r, m⟩ := t
  dsimp only at pc stack thread self wide slice walked
  subst pc
  have f := walked.paused.frame
  have seat := env.seat f frame
  have words := walked.paused.words
  have high (off : Nat) (fits : off + 8 ≤ 56) :
      readLE m (c.vm + 384 + BitVec.ofNat 64 off) 8 =
        readLE start (c.vm + 384 + BitVec.ofNat 64 off) 8 :=
    f.read (env.fixed.2.2.field off 8 fits)
  have program : readLE m (c.vm + 392) 8 = readLE start (c.vm + 392) 8 := by
    simpa [BitVec.add_assoc] using high 8 (by decide)
  have version : readLE m (c.vm + 384) 8 = readLE start (c.vm + 384) 8 := by
    simpa using high 0 (by decide)
  have mode := env.mode
  unfold Mode at mode
  unfold finalCode Call.version
  cases kind : c.witness with
  | true =>
    rw [kind] at mode
    obtain ⟨u, path, pc1, sp1, g1, a5, a6, a7, a8, a10, a12, a16, mem1⟩ :=
      skipRemoval (r := r) seat stack self (words.get rfl) (words.get rfl)
        (program ▸ mode.1) (version.trans mode.2)
    refine .block ⟨u, path, rfl⟩ fun v (same : u = v) => .done ?_
    rw [← same]
    exact ⟨src, cap, pc1, ⟨sp1, g1.trans thread, a10⟩, ⟨a7.trans wide, a12, a16⟩,
      ⟨a5.trans slice.1, a6.trans slice.2.1, a8.trans slice.2.2⟩,
      mem1 ▸ walked.raise (Nat.le_add_right _ _)⟩
  | false =>
    rw [kind] at mode
    obtain ⟨u, path, pc1, sp1, g1, a5, a6, a8, a9, a10, a11, a7, a16, mem1⟩ :=
      startRemoval (r := r) seat stack self (words.get rfl) (program.trans mode)
    have removing : Removing p H I sp depth c flags start keys sigs recs cost 0
        (script.drop cur.sep) u :=
      ⟨pc1, ⟨sp1, g1.trans thread, a10⟩, ⟨by simpa [word] using a9, a11⟩, ⟨a7.trans wide, a16⟩,
        ⟨src, cap, a5.trans slice.1, a6.trans slice.2.1, a8.trans slice.2.2, mem1 ▸ walked.coded⟩,
        mem1 ▸ walked.paused, mem1 ▸ walked.tables⟩
    refine .block ⟨u, path, removing⟩ fun v removing => ?_
    refine (removing.finish (rest := c.sigs.reverse) env frame all rfl (Nat.zero_le _) room
      moves alloc).bind fun u removed => ?_
    rw [List.map_reverse] at removed ⊢
    exact Served.block (removed.trimmed env frame) fun _ done => .done done

end BtcLean.Impl.ISA.RV64.Multisig
