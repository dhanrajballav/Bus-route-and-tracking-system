import java.util.*;
public class main {

    // ===================== GRAPH =====================
    static class Edge {
        String to;
        int dist;
        Edge(String to, int dist) { this.to = to; this.dist = dist; }
    }

    static class PathResult {
        List<String> path = new ArrayList<>();
        int distance = -1; // -1 means no path
    }

    static class RouteGraph {
        private final Map<String, List<Edge>> adj = new HashMap<>();

        void addRoute(String a, String b, int d) {
            if (a == null || b == null) return;
            a = a.trim(); b = b.trim();
            if (a.isEmpty() || b.isEmpty() || a.equalsIgnoreCase(b) || d <= 0) return;
            for (String stop : adj.keySet()) {
                if (stop.equalsIgnoreCase(a)) a = stop;
                if (stop.equalsIgnoreCase(b)) b = stop;
            }
            adj.computeIfAbsent(a, k -> new ArrayList<>()).add(new Edge(b, d));
            adj.computeIfAbsent(b, k -> new ArrayList<>()).add(new Edge(a, d));
        }

        boolean hasStop(String s) {
            if (s == null) return false;
            s = s.trim();
            for (String stop : adj.keySet()) if (stop.equalsIgnoreCase(s)) return true;
            return false;
        }

        String canonicalStop(String s) {
            if (s == null) return "";
            s = s.trim();
            for (String stop : adj.keySet()) if (stop.equalsIgnoreCase(s)) return stop;
            return s;
        }

        void display() {
            System.out.println("\n--- Route Network ---");
            for (Map.Entry<String, List<Edge>> e : adj.entrySet()) {
                StringBuilder sb = new StringBuilder(e.getKey() + " -> ");
                for (Edge ed : e.getValue()) sb.append(ed.to).append("(").append(ed.dist).append("km) ");
                System.out.println(sb);
            }
        }

        // Dijkstra: shortest distance. Time O((V+E) log V)
        PathResult shortestPath(String src, String dst) {
            PathResult res = new PathResult();
            src = canonicalStop(src); dst = canonicalStop(dst);
            if (!hasStop(src) || !hasStop(dst)) return res;

            Map<String, Integer> dist = new HashMap<>();
            Map<String, String> prev = new HashMap<>();
            for (String s : adj.keySet()) dist.put(s, Integer.MAX_VALUE);
            dist.put(src, 0);

            PriorityQueue<Object[]> pq = new PriorityQueue<>((x, y) -> Integer.compare((int) x[1], (int) y[1]));
            pq.add(new Object[]{src, 0});

            while (!pq.isEmpty()) {
                Object[] cur = pq.poll();
                String u = (String) cur[0];
                int d = (int) cur[1];
                if (d > dist.get(u)) continue;
                if (u.equals(dst)) break;
                for (Edge e : adj.get(u)) {
                    int nd = d + e.dist;
                    if (nd < dist.get(e.to)) {
                        dist.put(e.to, nd);
                        prev.put(e.to, u);
                        pq.add(new Object[]{e.to, nd});
                    }
                }
            }
            if (dist.get(dst) == Integer.MAX_VALUE) return res;
            res.distance = dist.get(dst);
            res.path = buildPath(prev, src, dst);
            return res;
        }

        // BFS: path with fewest stops. Time O(V+E)
        List<String> minStopsPath(String src, String dst) {
            src = canonicalStop(src); dst = canonicalStop(dst);
            if (!hasStop(src) || !hasStop(dst)) return new ArrayList<>();
            Queue<String> q = new LinkedList<>();
            Set<String> visited = new HashSet<>();
            Map<String, String> prev = new HashMap<>();
            q.add(src);
            visited.add(src);
            while (!q.isEmpty()) {
                String u = q.poll();
                if (u.equals(dst)) return buildPath(prev, src, dst);
                for (Edge e : adj.get(u)) {
                    if (visited.add(e.to)) {
                        prev.put(e.to, u);
                        q.add(e.to);
                    }
                }
            }
            return new ArrayList<>();
        }

        private List<String> buildPath(Map<String, String> prev, String src, String dst) {
            LinkedList<String> path = new LinkedList<>();
            for (String at = dst; at != null; at = prev.get(at)) path.addFirst(at);
            return path.getFirst().equals(src) ? path : new ArrayList<>();
        }
    }

    // ===================== MODELS =====================
    static class Ticket {
        int pnr;
        String passenger;
        int busId;
        String from, to;
        int fare;
        int seatNo;          // 0 if waitlisted
        String status;       // CONFIRMED / WAITING / CANCELLED

        Ticket(int pnr, String passenger, int busId, String from, String to, int fare) {
            this.pnr = pnr; this.passenger = passenger; this.busId = busId;
            this.from = from; this.to = to; this.fare = fare;
        }

        @Override
        public String toString() {
            return "PNR: " + pnr + " | " + passenger + " | Bus " + busId + " | " + from + " -> " + to
                    + " | Fare: Rs." + fare + " | Seat: " + (seatNo == 0 ? "-" : seatNo) + " | " + status;
        }
    }

    static class Bus {
        int id;
        String name;
        List<String> stops;
        int capacity;
        Ticket[] seats;                          // index 1..capacity
        Queue<Ticket> waitlist = new LinkedList<>();

        Bus(int id, String name, List<String> stops, int capacity) {
            this.id = id; this.name = name; this.stops = stops; this.capacity = capacity;
            this.seats = new Ticket[capacity + 1];
        }

        // Bus serves from -> to only if 'from' comes before 'to' on its route
        boolean serves(String from, String to) {
            if (from == null || to == null) return false;
            int i = -1, j = -1;
            for (int k = 0; k < stops.size(); k++) {
                if (stops.get(k).equalsIgnoreCase(from.trim())) i = k;
                if (stops.get(k).equalsIgnoreCase(to.trim())) j = k;
            }
            return i >= 0 && j >= 0 && i < j;
        }

        int freeSeat() {
            for (int i = 1; i <= capacity; i++) if (seats[i] == null) return i;
            return 0;
        }

        int availableSeats() {
            int c = 0;
            for (int i = 1; i <= capacity; i++) if (seats[i] == null) c++;
            return c;
        }
    }

    // ===================== BOOKING SYSTEM =====================
    static class BookingSystem {
        static final int RATE_PER_KM = 2;

        RouteGraph graph = new RouteGraph();
        Map<Integer, Bus> buses = new HashMap<>();
        Map<Integer, Ticket> tickets = new HashMap<>();
        Stack<Ticket> cancelHistory = new Stack<>();
        int pnrCounter = 1000;

        void addBus(int id, String name, int capacity, String... stops) {
            buses.put(id, new Bus(id, name, new ArrayList<>(Arrays.asList(stops)), capacity));
        }

        List<Bus> searchBuses(String from, String to) {
            List<Bus> result = new ArrayList<>();
            for (Bus b : buses.values()) if (b.serves(from, to)) result.add(b);
            result.sort(Comparator.comparingInt(b -> b.id));
            return result;
        }

        int calculateFare(String from, String to) {
            PathResult r = graph.shortestPath(from, to);
            return r.distance < 0 ? -1 : r.distance * RATE_PER_KM;
        }

        Ticket bookTicket(String name, int busId, String from, String to) {
            Bus bus = buses.get(busId);
            if (bus == null) { System.out.println("Invalid bus id."); return null; }
            if (!bus.serves(from, to)) { System.out.println("This bus does not run from " + from + " to " + to); return null; }
            int fare = calculateFare(from, to);
            if (fare < 0) { System.out.println("No route available."); return null; }

            Ticket t = new Ticket(++pnrCounter, name, busId, from, to, fare);
            int seat = bus.freeSeat();
            if (seat != 0) {
                t.seatNo = seat;
                t.status = "CONFIRMED";
                bus.seats[seat] = t;
            } else {
                t.status = "WAITING";
                bus.waitlist.add(t);
            }
            tickets.put(t.pnr, t);
            return t;
        }

        boolean cancelTicket(int pnr) {
            Ticket t = tickets.get(pnr);
            if (t == null || t.status.equals("CANCELLED")) return false;
            Bus bus = buses.get(t.busId);

            if (t.status.equals("CONFIRMED")) {
                bus.seats[t.seatNo] = null;
                int freed = t.seatNo;
                // promote first waiting passenger (FIFO)
                Ticket next = bus.waitlist.poll();
                if (next != null) {
                    next.seatNo = freed;
                    next.status = "CONFIRMED";
                    bus.seats[freed] = next;
                    System.out.println("Waiting passenger promoted: " + next);
                }
            } else {
                bus.waitlist.remove(t);
            }
            t.status = "CANCELLED";
            t.seatNo = 0;
            cancelHistory.push(t);
            return true;
        }

        void showSeatMap(int busId) {
            Bus b = buses.get(busId);
            if (b == null) { System.out.println("Invalid bus id."); return; }
            System.out.println("\nBus " + b.id + " (" + b.name + ") Route: " + String.join(" -> ", b.stops));
            System.out.println("Available: " + b.availableSeats() + "/" + b.capacity + " | Waiting: " + b.waitlist.size());
            for (int i = 1; i <= b.capacity; i++) {
                System.out.print("[" + i + (b.seats[i] == null ? ":O" : ":X") + "] ");
                if (i % 4 == 0) System.out.println();
            }
            System.out.println("\n(O = free, X = booked)");
        }
    }

    // ===================== MAIN =====================
    static void seedData(BookingSystem s) {
        s.graph.addRoute("Aurangabad", "Jalna", 60);
        s.graph.addRoute("Aurangabad", "Ahmednagar", 115);
        s.graph.addRoute("Aurangabad", "Nashik", 185);
        s.graph.addRoute("Jalna", "Jalgaon", 145);
        s.graph.addRoute("Ahmednagar", "Pune", 120);
        s.graph.addRoute("Nashik", "Pune", 210);
        s.graph.addRoute("Nashik", "Mumbai", 165);
        s.graph.addRoute("Pune", "Mumbai", 150);

        s.addBus(101, "Shivneri Express", 8, "Aurangabad", "Ahmednagar", "Pune", "Mumbai");
        s.addBus(102, "Nashik Fast", 6, "Aurangabad", "Nashik", "Mumbai");
        s.addBus(103, "Marathwada Link", 6, "Jalna", "Aurangabad", "Ahmednagar", "Pune");
    }

    static int readInt(Scanner sc, String msg) {
        System.out.print(msg);
        while (true) {
            try { return Integer.parseInt(sc.nextLine().trim()); }
            catch (NumberFormatException e) { System.out.print("Enter a valid number: "); }
        }
    }

    static String readStr(Scanner sc, String msg) {
        System.out.print(msg);
        return sc.nextLine().trim();
    }

    public static void main(String[] args) {
        BookingSystem sys = new BookingSystem();
        seedData(sys);
        Scanner sc = new Scanner(System.in);

        while (true) {
            System.out.println("\n========= BUS ROUTE & TICKETING SYSTEM =========");
            System.out.println("1. View route network");
            System.out.println("2. Add new route (road between stops)");
            System.out.println("3. Search buses (from -> to)");
            System.out.println("4. Shortest path & fare (Dijkstra)");
            System.out.println("5. Fewest stops path (BFS)");
            System.out.println("6. Book ticket");
            System.out.println("7. Cancel ticket");
            System.out.println("8. View ticket by PNR");
            System.out.println("9. View seat map of a bus");
            System.out.println("10. View last cancelled ticket (Stack)");
            System.out.println("0. Exit");
            int ch = readInt(sc, "Choice: ");

            switch (ch) {
                case 1:
                    sys.graph.display();
                    break;
                case 2: {
                    String a = readStr(sc, "Stop A: ");
                    String b = readStr(sc, "Stop B: ");
                    int d = readInt(sc, "Distance (km): ");
                    sys.graph.addRoute(a, b, d);
                    System.out.println("Route added.");
                    break;
                }
                case 3: {
                    String f = readStr(sc, "From: ");
                    String t = readStr(sc, "To: ");
                    List<Bus> list = sys.searchBuses(f, t);
                    if (list.isEmpty()) System.out.println("No direct bus found.");
                    for (Bus b : list)
                        System.out.println("Bus " + b.id + " | " + b.name + " | Seats left: " + b.availableSeats()
                                + " | Route: " + String.join(" -> ", b.stops));
                    break;
                }
                case 4: {
                    String f = readStr(sc, "From: ");
                    String t = readStr(sc, "To: ");
                    PathResult r = sys.graph.shortestPath(f, t);
                    if (r.distance < 0) System.out.println("No path found.");
                    else System.out.println("Path: " + String.join(" -> ", r.path) + "\nDistance: " + r.distance
                            + " km | Fare: Rs." + r.distance * BookingSystem.RATE_PER_KM);
                    break;
                }
                case 5: {
                    String f = readStr(sc, "From: ");
                    String t = readStr(sc, "To: ");
                    List<String> p = sys.graph.minStopsPath(f, t);
                    if (p.isEmpty()) System.out.println("No path found.");
                    else System.out.println("Path: " + String.join(" -> ", p) + " (" + (p.size() - 1) + " hops)");
                    break;
                }
                case 6: {
                    String name = readStr(sc, "Passenger name: ");
                    String f = readStr(sc, "From: ");
                    String t = readStr(sc, "To: ");
                    List<Bus> list = sys.searchBuses(f, t);
                    if (list.isEmpty()) { System.out.println("No direct bus found."); break; }
                    for (Bus b : list)
                        System.out.println("Bus " + b.id + " | " + b.name + " | Seats left: " + b.availableSeats());
                    int id = readInt(sc, "Enter bus id: ");
                    Ticket tk = sys.bookTicket(name, id, f, t);
                    if (tk != null) System.out.println("\nBooked!\n" + tk);
                    break;
                }
                case 7: {
                    int pnr = readInt(sc, "Enter PNR: ");
                    System.out.println(sys.cancelTicket(pnr) ? "Ticket cancelled." : "Invalid or already cancelled PNR.");
                    break;
                }
                case 8: {
                    int pnr = readInt(sc, "Enter PNR: ");
                    Ticket tk = sys.tickets.get(pnr);
                    System.out.println(tk == null ? "Ticket not found." : tk.toString());
                    break;
                }
                case 9:
                    sys.showSeatMap(readInt(sc, "Bus id: "));
                    break;
                case 10:
                    if (sys.cancelHistory.isEmpty()) System.out.println("No cancellations yet.");
                    else System.out.println("Last cancelled: " + sys.cancelHistory.peek());
                    break;
                case 0:
                    System.out.println("Thank you!");
                    sc.close();
                    return;
                default:
                    System.out.println("Invalid choice.");
            }
        }
    }
}