import BtcLean.Impl.ISA.X86.ExecuteDupDispatch

/-!
  # Charging OP_DUP in the x86-64 opcode method

  Both record loads and the dispatch lookup use the same mapped
  opcode byte. The operation count changes before the helper reads
  the old stack top.

  Checked claims:
  * The count store and prologues leave the stack and source slice intact.
  * With fewer than 201 preceding operations the checked method adds
    one to both the operation count and the main stack depth.
-/


namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len cap : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}

private theorem sameSlice {a : Word} {out : Memory}
    (same : ∀ k, k + 8 ≤ 24 → readLE out (a + word k) 8 = readLE heap (a + word k) 8)
    (slice : SliceAt heap a ptr len cap) : SliceAt out a ptr len cap :=
  ⟨(same 0 (by decide)).trans slice.1, (same 8 (by decide)).trans slice.2.1,
    (same 16 (by decide)).trans slice.2.2⟩

/-- On handler entry the count and link stores leave the engine
stack header and its former top slot unchanged. -/
theorem dupInputs (space : PushSpace p sp vm main data size (d + 1) slots)
    (gap : DisjointRead sp 440 vm 440)
    (head : SliceAt heap (vm + 288) main (word (d + 1)) (word slots))
    (slice : SliceAt heap (StackPush.slot main d) ptr len cap) (total : Nat) :
    SliceAt (nopOutputAt heap sp vm total) (vm + 288) main (word (d + 1)) (word slots) ∧
    SliceAt (nopOutputAt heap sp vm total) (StackPush.slot main d) ptr len cap := by
  have fits := space.fits
  have before : 24 * d + 24 ≤ 24 * slots := by omega
  have keep {a : Word} (spills : DisjointRead sp 440 a 24)
      (counter : DisjointRead (vm + 376) 8 a 24) (k : Nat) (ok : k + 8 ≤ 24) :=
    nopOutputAt_read total (fun i hi => le_trans (by decide : 152 ≤ 440)
      (spills.field k 8 ok i hi)) (counter.field k 8 ok) heap
  exact ⟨sameSlice (keep (gap.field 288 24 (by decide))
      (DisjointRead.atOffsets _ (by decide))) head,
    sameSlice (keep (space.frame.flip.field (24 * d) 24 before)
      ((space.away.flip.storeField 376 8 (by decide)).field (24 * d) 24 before)) slice⟩

/-- The counter update survives the call, all helper writes and both
enclosing epilogues. -/
theorem dupCount (space : PushSpace p (child old) vm main data size (d + 1) slots)
    (deep : DupFrame p live old vm main slots)
    (gap : DisjointRead (child old) 440 vm 440) (heap : Memory) (total : Nat)
    (ptr len cap : Word) :
    readLE (dupOutput heap (child old) vm main total d ptr len cap) (vm + 376) 8 =
      word total := by
  have dest := space.away.storeField _ _ space.fits
  exact (dupCall_read (deep.engine.field 376 8 (by decide))
      (DisjointRead.atOffsets vm (by decide)) (dest.field 376 8 (by decide)) _ _ _ _ _).trans
    (nopOutputAt_links total gap heap).1

/-- From the reached executeOpcode call on OP_DUP, the actual linked
dispatch and helper return to Step with the count incremented and
the same header in both top slots. -/
theorem OpcodeCall.dup (call : OpcodeCall heap (child old) fs vm (r 14) 118 t)
    (charge : n < 201) (bound : d + 1 ≤ 1000) (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : DispatchImages p live old m)
    (helper : Loaded live old m btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size))
    (deep : DupFrame p live old vm main slots)
    (space : PushSpace p (child old) vm main (r 0) size (d + 1) slots)
    (free : StackClear live old) (clear : Clear old vm 440)
    (keep : Preserved live old 296 m heap)
    (room : (readLE m (r 14 + 16) 8).toNat < (dupBase (child old) + 128).toNat)
    (tap : readLE heap (vm + 424) 8 = 0) (context : NopContextAt heap vm n)
    (head : SliceAt heap (vm + 288) main (word (d + 1)) (word slots))
    (slice : SliceAt heap (StackPush.slot main d) ptr len cap) :
    Returns p t (fun u =>
      DupBack heap (child old) fs vm (r 14) main (n + 1) d slots ptr len cap u ∧
      readLE u.mem (vm + 376) 8 = word (n + 1)) := by
  obtain ⟨_, _, path, selected⟩ := call.countedWith
    (countedAt (op := 118) charge (by decide) (by decide) (by decide))
    engine env ctx code free clear keep tap context
  obtain ⟨header, item⟩ := dupInputs space (separate clear) head slice (n + 1)
  obtain ⟨before, u, trace, decode, last, result⟩ :=
    selected.dup bound engine env ctx code helper deep space free clear keep room header item
  refine ⟨before, u, path.trans trace, decode, last, result, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := result
  rw [mem]
  exact dupCount space deep (separate clear) heap (n + 1) ptr len cap

end BtcLean.Impl.ISA.X86.Execute
