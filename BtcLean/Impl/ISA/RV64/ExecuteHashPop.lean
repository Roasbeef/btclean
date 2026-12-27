import BtcLean.Impl.ISA.RV64.ExecuteHashEnter

/-!
  # Pop the hash input from the main stack

  The zero-index nipN proof for PopBool also applies to the
  slice consumed by opcodeHash160.

  Checked claims:
  * The nested helper takes the actual occupied slot at positive depth.
  * Its checked RET reaches the handler's nil-error branch with
    all three words of that slot and the depth decremented.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}


/-- The two prologue stores miss every read outside the joint frame. -/
theorem hashSpills_framed (m : Memory) (sp ra vm : Word) :
    Framed m (hashSpills m sp ra vm) sp 296 := by
  intro a n sep
  exact ((sep.storeField 288 8 (by decide)).read_store _ _).trans
    ((sep.storeField 136 8 (by decide)).read_store _ _)

/-- The handler calls nipN with index zero. Its checked return
supplies the original top slice and leaves exactly d items. -/
theorem hashPop (bound : d + 1 ≤ 1000) (start : HashCall (sp + 248) vm g s)
    (mapped : Mapped btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160 s.mem)
    (ex : TextAccess p btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (safe : DisjointRead sp 296 btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (nip : Mapped btcdRV64NipNBase btcdRV64NipN s.mem)
    (nipEx : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (nipSafe : DisjointRead sp 136 btcdRV64NipNBase btcdRV64NipN.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (link : DataAccess p.readable sp 8)
    (guard : DataAccess p.readable (g + 16) 8)
    (guardSafe : DisjointRead sp 296 (g + 16) 8)
    (room : (readLE s.mem (g + 16) 8).toNat < (sp + 128).toNat)
    (touch : DataAccess p.readable vm 1)
    (read : Span p.readable (vm + 288) 24) (align : (vm + 288).toNat % 8 = 0)
    (update : DataAccess p.writable (vm + 288 + 8) 8)
    (data : Span p.readable (StackPush.slot main d) 24)
    (first : (StackPush.slot main d).toNat % 8 = 0)
    (apart : DisjointRead sp 296 (vm + 288) 24)
    (slot : DisjointRead sp 296 (StackPush.slot main d) 24)
    (header : SliceAt s.mem (vm + 288) main (word (d + 1)) 1003)
    (elem : SliceAt s.mem (StackPush.slot main d) value len cap) :
    ∃ v, CheckedTrace p s v ∧ v.pc = btcdRV64NipNBase ∧
      v.regs 1 = btcdRV64OpcodeHash160Base + 60 ∧ v.regs 10 = vm + 288 ∧ v.regs 11 = 0 ∧
      Returns p v (fun t =>
        t.pc = btcdRV64OpcodeHash160Base + 60 ∧ t.regs 2 = sp + 136 ∧ t.regs 27 = g ∧
        t.mem = nippedAt (hashSpills s.mem sp (s.regs 1) vm) sp (vm + 288)
          (btcdRV64OpcodeHash160Base + 60) d ∧
        t.regs 10 = value ∧ t.regs 11 = len ∧ t.regs 12 = cap ∧ t.regs 13 = 0 ∧ t.regs 14 = 0) := by
  obtain ⟨pc, r, m⟩ := s
  obtain ⟨whereAt, _, stack, thread, _, _, _, _, arg⟩ := start
  dsimp only at whereAt stack thread arg mapped nip room header elem
  subst pc
  have higher : (sp + 128).toNat ≤ (sp + 248).toNat := by
    have := write.1
    rw [BitVec.toNat_add, BitVec.toNat_add]
    change (sp.toNat + 128) % 2 ^ 64 ≤ (sp.toNat + 248) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨⟨pc, a, out⟩, path, begin, addr, top, tg, ptr, zero, same⟩ :=
    hashEnter (r := r) mapped ex safe write aligned stack (by rw [thread]; exact guard)
      (by rw [thread]; exact room.trans_le higher) arg touch
  dsimp only at begin addr top tg ptr zero same
  subst pc out
  have saved := hashSpills_framed m sp (r 1) vm
  have head : readLE (hashSpills m sp (r 1) vm) (vm + 288) 8 = main :=
    (saved _ _ (by simpa using apart.field 0 8 (by decide))).trans (by simpa using header.1)
  have slice : SliceAt (hashSpills m sp (r 1) vm) (StackPush.slot main d) value len cap := by
    have field (off : Word) (fits : off.toNat + 8 ≤ 24) :=
      saved (StackPush.slot main d + off) 8 (by simpa using slot.field off.toNat 8 fits)
    simp (disch := decide) only [SliceAt, field]
    exact elem
  have depth := (saved _ _ (apart.field 8 8 (by decide))).trans header.2.1
  have goroutine := tg.trans thread
  refine ⟨_, path, rfl, addr, ptr, zero, ?_⟩
  obtain ⟨before, t, run, ret, last, dest, back, gs, out, result⟩ :=
    nipTop (r := a) (bound.trans (by decide)) (path.mapped nip nipEx.2) nipEx nipSafe
      (by simpa using write.field 0 136 (by decide)) aligned link top
      (by rw [goroutine]; exact guard) (by rw [goroutine, saved _ _ guardSafe]; exact room)
      read align update data first (by simpa using apart.storeField 0 136 (by decide))
      (by simpa using slot.storeField 0 136 (by decide)) ptr zero
      (by rw [addr]; decide) head depth slice
  rw [addr] at out
  exact ⟨before, t, run, ret, last, dest.trans addr, back.trans top,
    gs.trans goroutine, out, result⟩

end BtcLean.Impl.ISA.RV64.Execute
