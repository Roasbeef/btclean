import BtcLean.Impl.ISA.Spend.RunNop
import BtcLean.Impl.ISA.X86.EvalOverFailure
import BtcLean.Impl.ISA.X86.EvalNopReturn

/-!
  # Both returns from the x86-64 singleton loop

  An OP_NOP needs no extra storage. One loop can therefore carry
  either a null vector or an allocated payload. The status write
  must miss the element and its contents on both exits.

  Checked claims:
  * At the script end the linked interpreter returns true with
    the represented singleton, count and caller state.
  * At count 201 a further OP_NOP returns false with count 202
    and the same singleton, even if more script bytes follow.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Copy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (ExecState ScriptError)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {live : Word → Prop}
  {base low sp fs err ret canary data stop fresh buf cap : Word}
  {n : Nat} {op : UInt8} {item bytes tail : List UInt8} {s : State}

/-- The singleton has a vector header and exactly the specified bytes. -/
abbrev ItemBytes (fresh buf cap : Word) (item : List UInt8) (mem : Memory) : Prop :=
  Output.Holds mem fresh buf cap item

/-- The machine restores its caller and reports the independent result.
Success preserves the exact stack and count. Failure can only be the
first excess charge and leaves the item available for destruction. -/
def ItemOutcome (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (low sp fs err ret fresh buf cap : Word) (item : List UInt8) (n : Nat)
    (result : Except ScriptError ExecState) (t : State) : Prop :=
  match result with
  | .ok state =>
    n ≤ 201 ∧ state = Spend.nopState [item] (n + 1) n ∧
    t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
    (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 n ∧
    (err ≠ 0 → (readLE t.mem err 4).truncate 32 = 0) ∧
    Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24) ∧
    ItemBytes fresh buf cap item t.mem ∧ Numeric.Effects live r low sp err m t.mem
  | .error e =>
    201 < n ∧ e = .opCount ∧
    CountFailure (ItemBytes fresh buf cap item) live r m low sp fs err ret fresh t

private theorem statusStore {v : Word} (h : ItemBytes fresh buf cap item m)
    (safe : DisjointRead err 4 fresh 24 ∧ DisjointRead err 4 buf item.length) :
    ItemBytes fresh buf cap item (storeLE 4 m err v) := by
  have write : Scan.Framed m (storeLE 4 m err v) err 4 :=
    fun _ _ apart => apart.read_store _ _
  exact ⟨h.1.after fun i hi => write _ _ (safe.1.field i 8 hi),
    fun i hi => (write.byte safe.2 hi).trans (h.2 i hi)⟩

/-- At the final position update the saved cursor equals the script end.
The checked return preserves both the item and the operation count. -/
theorem ItemSite.returns_end (within : n ≤ 201)
    (site : ItemSite (ItemBytes fresh buf cap item) p live r m base low sp fs err ret
      data stop fresh n s)
    (prog : Program p m base sp fs err canary ret r data stop (op :: List.replicate n 97))
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : LoopAccess p (ItemBytes fresh buf cap item) low sp (r 7) fs)
    (safe : err ≠ 0 → DisjointRead err 4 fresh 24 ∧ DisjointRead err 4 buf item.length) :
    Returns p s (ItemOutcome live r m low sp fs err ret fresh buf cap item n
      (.ok (Spend.nopState [item] (n + 1) n))) := by
  obtain ⟨pc, regs, flags, out, seg⟩ := s
  obtain ⟨addr, tls, ⟨top, bp, _⟩, frame, cursor, count⟩ := site
  dsimp only at addr tls top bp frame cursor count
  subst pc seg
  have length : (op :: List.replicate n 97).length = n + 1 := by simp
  have final : readLE out (sp + 184#64) 8 = readLE out (sp + 144#64) 8 := by
    rw [cursor, frame.last, ← length, ← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel]
  obtain ⟨before, after, path, dec, step, addr, thread, restored, success, done⟩ :=
    returns_balanced (f := flags) frame.exit top bp final frame.depth
  refine ⟨before, after, path, dec, step, within, rfl, addr, thread, restored, success, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [done, final_read (DisjointRead.atOffsets sp (by decide))
      (fun nz => (frame.exit.out nz).2.field 100 4 (by decide))]
    exact count
  · intro nz
    rw [done, reportSuccess, ite_eq_right nz, Btcd.RiscV.readLE_store32]
    rfl
  · rw [done]
    exact frame.header.after fun i hi =>
      final_read ((reserved.away.flip.storeField 108 4 (by decide)).field i 8 hi)
        (fun nz => (reserved.status nz).2.field i 8 hi)
  · rw [done, reportSuccess]
    have kept := env.stable (NopWrites.position sp out) frame.item
    split
    · exact kept
    · exact statusStore kept (safe ‹_›)
  · rw [done]
    exact frame.effects

/-- With 201 preceding counted operations the checked reader and
charge return the count error, regardless of the unread suffix. -/
theorem ItemSite.returns_excess
    (site : ItemSite (ItemBytes fresh buf cap item) p live r m base low sp fs err ret
      data stop fresh 201 s)
    (prog : Program p m base sp fs err canary ret r data stop bytes)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : LoopAccess p (ItemBytes fresh buf cap item) low sp (r 7) fs)
    (inputs : NopInputs p live m r base low sp err data bytes.length)
    (safe : err ≠ 0 → DisjointRead err 4 fresh 24 ∧ DisjointRead err 4 buf item.length)
    (more : 202 < bytes.length) (suffix : bytes.drop 202 = 97 :: tail) :
    Returns p s (CountFailure (ItemBytes fresh buf cap item) live r m low sp fs err ret fresh) := by
  obtain ⟨_, ⟨pc, rs, fl, mem, seg⟩, run, addr, tls, ⟨_, bp, _⟩, ok, frame, _, opcode, count⟩ :=
    site.readNop prog reserved env inputs more suffix
  dsimp only at addr tls bp ok frame opcode count
  subst pc seg
  apply Returns.prepend run
  apply frame.returns_excess reserved env prog.reader.exec bp ok opcode count
  intro heap h
  unfold countError
  split
  · exact h
  · exact statusStore h (safe ‹_›)

end BtcLean.Impl.ISA.X86.Eval.Copy
