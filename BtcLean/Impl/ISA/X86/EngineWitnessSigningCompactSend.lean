import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactEntry

/-!
  # The compact writer reaches the SHA method

  Checked claims:
  * The actual stack, table and count justify every checked send.
  * The reached SHA entry has the matching method and caller state.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The writer stores its spills, fills the slice and pushes one SHA link. -/
def compactPush (m : Memory) (sp bp : Word) (n : Nat) : Memory :=
  storeLE 8 (compactBytes (compactSaved m (sp + 8) bp writerPtr hashPtr buffer) buffer (word n))
    sp (compactLink (word n))

/-- A count writer executes the actual selected arm and method call. -/
structure CompactSend (sp : Word) (n : Nat) (s t : State) : Prop where
  /-- The trace includes the method call. -/
  trace : CheckedTrace (hashAccess permissions) s t
  /-- The actual target register identifies the linked method. -/
  pc : t.pc = btcdAMD64ShaWriteBase ∧ t.regs 2 = btcdAMD64ShaWriteBase
  /-- The stack, thread, vector and TLS reflect the caller's prologue. -/
  caller : t.regs 4 = sp ∧ t.regs 5 = sp + 8 + 32 ∧ t.regs 14 = 0x6000 ∧
    t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The arguments include the branch-dependent count. -/
  args : t.regs 0 = hashPtr ∧ t.regs 3 = buffer ∧
    t.regs 1 = compactSize (word n) ∧ t.regs 7 = 8
  /-- The saved BP comes from the reached caller. -/
  mem : t.mem = compactPush s.mem sp (s.regs 5) n

/-- The live writer and measured count give an actual checked call
with the selected scratch bytes and return address. -/
theorem CompactEntry.send (entry : CompactEntry sp link n s)
    (ready : WireWriter s.mem prior) : ∃ t, CompactSend sp n s t := by
  have img := SigningSerial.countEncoder ready.linked
  obtain ⟨top, thread, low, high⟩ := entry.caller
  obtain ⟨table, receiver⟩ := entry.writer
  obtain ⟨addr, len, cap⟩ := entry.slice
  obtain ⟨count, limit⟩ := entry.count
  obtain ⟨lo, hi⟩ := entry.room
  have highBound : serializerSP.toNat ≤ 0x9000 := by decide
  have bound : (sp + 8).toNat = sp.toNat + 8 := BitVec.toNat_add_of_lt
    (by change sp.toNat + 8 < 2 ^ 64; omega)
  have room : (sp + 8 + 40).toNat = (sp + 8).toNat + 40 := BitVec.toNat_add_of_lt
    (by change (sp + 8).toNat + 40 < 2 ^ 64; omega)
  have shrink : sp + 8 - 8 = sp := BitVec.add_sub_cancel _ _
  obtain ⟨t, trace, pc, stack, bp, gor, tls, zl, zh, obj, src, size, space, target, mem⟩ :=
    compactDispatch (sp := sp + 8) img.1 img.2.1 (Spend.xSlot entry.stack (by decide))
      (by rw [thread]; exact readable (by decide))
      (by rw [thread, ready.guard, room]; change 0x7000 < _; omega)
      (by rw [addr]; exact scratchSpace.2.2.2.1) entry.pc top len cap
      (by rw [count, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact limit)
      (by rw [table]; exact readable (by decide)) (by rw [table]; exact ready.table)
      (by
        rw [table]
        exact separate (by omega) (by decide)
          (.inl (le_trans (by omega : (sp + 8).toNat + 88 ≤ 0x9000) (by decide))))
      (by rw [table, addr]; exact separate (by decide) (by decide) (by decide))
      (by rw [shrink]; simpa using entry.stack.field 0 8 (by decide))
  rw [shrink, count, addr, table, receiver] at mem
  rw [count] at size
  exact ⟨t, hashAccess_trace trace, ⟨pc, target⟩,
    ⟨stack.trans shrink, bp, gor.trans thread, tls, zl.trans low, zh.trans high⟩,
    ⟨obj.trans receiver, src.trans addr, size, space⟩, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
